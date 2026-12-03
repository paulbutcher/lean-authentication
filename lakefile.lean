/-
Copyright (c) 2026 Paul Butcher. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lake
open System Lake DSL

package authentication where
  version := v!"0.27.1"
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`warningAsError, true⟩]

require json from git
  "https://github.com/paulbutcher/lean-json" @ "v0.4.0"

require leansqlite from git
  "https://github.com/leanprover/leansqlite" @ "v4.33.0"

require leanpostgres from git
  "https://github.com/paulbutcher/leanpostgres" @ "v0.10.0"

require leancurl from git
  "https://github.com/paulbutcher/leancurl" @ "v0.4.0"

require leancrypto from git
  "https://github.com/paulbutcher/leancrypto" @ "v0.5.0"

/-
The encoding a COSE key and a WebAuthn attestation object arrive in. Deterministic: one encoding
per value, and a decoder that refuses anything else, so bytes a signature covers cannot be
re-encoded into different ones. Pure Lean and requires nothing itself.
-/
require cbor from git
  "https://github.com/paulbutcher/lean-cbor" @ "v0.2.1"

/-
The one dependency needing a system library, `pkg-config` and OpenSSL 3 development headers. It is
confined to the federation targets (AUTH-6.11), so a consumer taking the magic link flow, either
SQL backend, or the authorisation server links none of it.
-/
require «lean-libcrypto» from git
  "https://github.com/paulbutcher/lean-libcrypto" @ "v0.4.0"

/-
JOSE, and the backend that gives it the elliptic curve half. `lean-jose` is pure Lean and holds the
algorithm allowlist in its `Policy`, so a token never selects the means of its own verification
(AUTH-6.5); `jose-libcrypto` supplies ES256 and the private key operations, over the binding below.
-/
require jose from git
  "https://github.com/paulbutcher/lean-jose" @ "v0.3.1"

require «jose-libcrypto» from git
  "https://github.com/paulbutcher/jose-libcrypto" @ "v0.3.0"

require leanaws from git
  "https://github.com/paulbutcher/lean-aws" @ "v0.4.1"

/-
The HTTP integration target's dependencies, and only its (AUTH-2.3). `lean-forms` and `lean-htmx`
are not among them: `Middleware.params` already decodes a form body, and nothing these routes do
needs a partial page update.
-/
require routing from git
  "https://github.com/paulbutcher/lean-routing" @ "v0.16.0"

require html from git
  "https://github.com/paulbutcher/lean-html" @ "v0.15.3"

require middleware from git
  "https://github.com/paulbutcher/lean-middleware" @ "v0.22.2"

/-- The submodules are globbed because `Authentication.Instances` is deliberately not imported by
the root: importing it is what turns the default `Clock` and `RandomBytes` on. -/
@[default_target]
lean_lib Authentication where
  globs := #[.andSubmodules `Authentication]

@[default_target]
lean_lib AuthenticationSql

/-
The schema each backend embeds with `include_str`. Declared as inputs so that editing a migration
rebuilds the module that embeds it: Lake traces a module by its own content, so without this the
old SQL stays compiled in and a changed migration is silently not applied.
-/
input_dir sqliteMigrations where
  path := "migrations/sqlite"
  text := true

input_dir postgresMigrations where
  path := "migrations/postgres"
  text := true

@[default_target]
lean_lib AuthenticationSqlite where
  needs := #[sqliteMigrations]

@[default_target]
lean_lib AuthenticationPostgres where
  needs := #[postgresMigrations]

@[default_target]
lean_lib AuthenticationPostmark

@[default_target]
lean_lib AuthenticationSes

@[default_target]
lean_lib AuthenticationHttp

/-- The authorisation server (§20). It needs no `require` of its own: percent-encoding comes
from `Std.Http`, which the toolchain ships, and everything else it uses is already here. -/
@[default_target]
lean_lib AuthenticationOAuth

/-- The federated sign-in protocol and the secrets it needs (AUTH-6.11). It is the target that
links OpenSSL, which is why it is its own and why the routes are not in `AuthenticationHttp`. -/
@[default_target]
lean_lib AuthenticationOidc

/-- The outbound fetch of AUTH-6.11, and only that: it knows nothing of OIDC or of the
authorisation server, so either may be wired to it without depending on the other. -/
@[default_target]
lean_lib AuthenticationFetch

/-- The federated sign-in routes (AUTH-6.11). Separate from `AuthenticationHttp` because mounting
these means linking OpenSSL, and mounting those must not. -/
@[default_target]
lean_lib AuthenticationOidcHttp

/-- WebAuthn: the messages an authenticator produces, and the verification of them. Its own target
for the reason `AuthenticationOidc` is, that checking a signature links OpenSSL and the magic link
flow must not, and it is the only target that reads CBOR. -/
@[default_target]
lean_lib AuthenticationPasskey

/-- The passkey routes. Separate from `AuthenticationHttp` because mounting these links OpenSSL
and mounting those must not, which is the reason `AuthenticationOidcHttp` is separate too. They
answer JSON: `navigator.credentials` is script-only, so the script is the client's and there is no
page here to render. -/
@[default_target]
lean_lib AuthenticationPasskeyHttp

/--
The sealing tool (§21). Its own library rather than modules of `AuthenticationOidc`, so that
nothing a consumer imports reaches it, and it adds no `require`: it links what that target
already links.
-/
lean_lib AuthSeal

/-- Named for the workspace rather than for this package, because `lake exe` resolves across the
whole of one and two executables of a name leave the invocation ambiguous. -/
@[default_target]
lean_exe «auth-seal» where
  root := `AuthSeal.Main

/--
Tests live in the `test/` subproject rather than here, so that a project depending on this one is
free to name its own modules `Tests.*` and acquires nothing this library does not ship.
-/
@[test_driver]
script tests (args) do
  let pkg ← getRootPackage
  let child ← IO.Process.spawn {
    cmd := "lake"
    args := #["test", "--"] ++ args.toArray
    cwd := pkg.dir / "test"
  }
  child.wait
