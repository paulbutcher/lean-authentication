# Changelog

## [0.27.1] - 2026-12-03

- Chore: bump dependencies.

## [0.27.0] - 2026-12-03

- Breaking: re-exports `lean-libcrypto` 0.4.0 and `jose-libcrypto` 0.3.0, whose `ParamValue.int`, `ParamValue.uint`, `PssSaltLength.bytes`, `Kdf.derive` and `Cipher.Ctx.getOctets` take a proof that the value is in range; supply one where a literal does not.

## [0.26.1] - 2026-11-24

- Chore: bump dependencies.

## [0.26.0] - 2026-11-24

- Breaking: requires Lean v4.36.0, so consumers must move to that toolchain.
- Chore: bump dependencies.

## [0.25.4] - 2026-11-13

- Chore: bump dependencies.

## [0.25.3] - 2026-11-06

- Chore: bump dependencies.

## [0.25.2] - 2026-11-06

- Chore: bump dependencies.

## [0.25.1] - 2026-11-03

- Chore: bump dependencies.

## [0.25.0] - 2026-10-30

- Chore: bump dependencies.

## [0.24.0] - 2026-10-27

- `Service.Ports.observeSendFailure` is told of every send that failed or was declined to a suppressed address, with the tenant, the kind of mail, its attempt or invitation id and the `SendError`, and never the address or the response.
- The SES and Postmark transports put the provider's error code at the start of a failure's `detail`.

## [0.23.0] - 2026-10-26

- The passkey sign-in completion answers `returnTo` beside `signedIn`, the ceremony's target if the tenant's allowlist still permits it and its default otherwise (AUTH-22.23).
- Breaking: `Passkey.Service.completeAuthentication` answers a `PasskeySignIn`, the `Outcome` with the ceremony's `returnTo`, in place of a bare `Outcome`.

## [0.22.0] - 2026-10-26

- Documentation lives in `docs/`: the supported use cases, and a guide for each whose code compiles in the suite.
- The README is a landing page, and the passkey and recovery plans are retired into the requirements.
- `Http.Config.onAdmitted` and `OidcHttp.Config.onAdmitted` report an account a sign-in created, with whether it is the tenant's first and its invitation's metadata (AUTH-13.6, AUTH-8.7).
- The conformance suite round-trips every audit event and every value each carries, not only the recovery events.
- Breaking: `SignInOutcome.unknownAddress` is removed, since nothing produced it; the response policy is asked only before mail is sent (AUTH-14.2.1).
- Breaking: `SignInResponse.notice` and `NoticeKind` are removed, since nothing sent a notice, as are `SignInMessage.addressNotRecognised`, `invitationRequired` and `domainNotAllowed`, which answered outcomes the policy never sees.

## [0.21.0] - 2026-10-26

- Recovery grants: an administrator issues one for an account nobody can sign in to, and it authorises a single passkey registration or provider link without a session, answering §18.1 (AUTH-9.10). Routes at `/t/<tenant>/passkey/recover` and `/t/<tenant>/federated/<provider>/recover`; the library returns the token and never delivers it.
- Issuing a grant revokes every session as `RevocationReason.recovery`, which until now nothing produced (AUTH-9.6).
- A whole passkey ceremony captured from Chrome's virtual authenticator is verified end to end, the assertion against the key its own registration carried (§18.3, AUTH-16.5).
- Two migrations to apply, `20261026120000_authentication_recovery` and `20261026130000_authentication_recovery_enrolment`, in both backends; nothing checks that you did, and a statement naming the missing column is where it surfaces.
- Breaking: `AuthStore` gains four operations and `AuditEvent` two cases, so a backend implementing the port and an exhaustive match over the events each stop compiling. `PurgeCounts` gains a field; `LinkFailure`, `Passkey.CeremonyRefusal` and `OidcHttp.Refusal` each gain a case; `PasskeyCeremony` and `FederationState` each gain one.
- An invitation to a tenant that does not admit the magic link is mailed a link to its first configured provider rather than to the accept route, which refuses there (AUTH-8.6); `Service.providerAcceptLink` builds one and `Service.invitationLink` chooses.
- `Service.createInvitation` and `Service.resendInvitation` answer `Except InvitationRefusal` in place of `Option`, and refuse `noWayToAccept` where nothing the tenant admits could ever accept one, rather than sending a dead link.

## [0.20.0] - 2026-10-24

- The HTTP routes are generic over `routing`'s `Engine`, so they run on `Std.Http.Server` or LeanIn; require `routing-std` or `routing-leanin` and write `Routing.StatelessHandler .std` where `Std.Http.Server.StatelessHandler` was.
- No route reads more than 1 MiB of a request body, answering `413` past it and `400` for one that is not UTF-8.

## [0.19.0] - 2026-10-24

- The route lists are exposed, so a consumer can combine them with its own in one `Routing.toHandler`.
- `OAuth.Http.Config` is indexed by its `Mount` in place of the `mountedAt` field.

## [0.18.0] - 2026-10-24

- Chore: bump dependencies.
- The OAuth endpoints' route tables are checked for shadowed routes at compile time.

## [0.17.1] - 2026-10-20

- Chore: bump dependencies.

## [0.17.0] - 2026-10-20

- Passkeys: WebAuthn registration and sign-in over discoverable credentials, in `AuthenticationPasskey` and `AuthenticationPasskeyHttp`, answering §18.3 (§22).
- `TenantConfig.originPolicy` says which kinds of credential may originate a session, so a tenant enforcing SSO can stop the magic link being a way around it (AUTH-9.9).
- `Service.unlinkIdentity` takes the tenant config, and counts the magic link as a way in only where the origin policy admits it (AUTH-6.8).
- Audit records naming `address-not-verified` read back as themselves rather than as a malformed address.

## [0.16.5] - 2026-09-15

- `auth-seal`, an executable that mints a sealing key, seals a provider secret under a `SecretRef`, and says whether a configured value still opens, so that a deployment no longer writes that tool for itself (§21); `SecretField.parse` reads the field names back.
- `Service.Outcome` carries the code the cross-device page shows, derived under the pepper the attempt was minted with rather than the current one, which after a rotation revealed a code the attempt then refused (AUTH-5.2.2, AUTH-15.7.2); `Service.revealedCode` names that pepper.
- The anti-forgery token on the sign-in forms and on the OAuth consent form is accepted under any pepper still inside its overlap window, so a rotation no longer refuses every form in flight (AUTH-14.1.4, AUTH-15.7.2).

## [0.16.4] - 2026-09-15

- `Oidc.TokenEndpoint.exchange` answers `ProviderTokens` rather than a bare token, so the exchange no longer assumes an ID token: it read `id_token` alone, which refused every sign-in through a provider that is not OpenID Connect (AUTH-6.9).

## [0.16.3] - 2026-09-15

- `OidcHttp.Config.observeRefusal` is handed every refusal the federated routes answer with, and the tenant and provider it was for, because the page they render will never say which one it was (AUTH-14.2.6).
- `LinkFailure.name` is the operator's name for a refused link, as the refusals around it already had.
- `Service.identify` answers `Except SessionRejection` rather than `Option`, so a cookie nothing matches, a revoked session and each of the two timeouts are told apart. `Store.sessionByDigest` reports the same, and `Session.identify` is now `Session.rejection`.
- `Oidc.beginFederated` answers `Except StartRefusal`, which tells a throttled start from a random source that has stopped answering.

## [0.16.2] - 2026-09-14

- An identity can be linked to the account already signed in, which is the only way in for a provider that discloses no address an account could match, such as Apple's private relay (AUTH-6.7.1). `POST` the federated start; the account comes from the session and never from the request.
- `Service.linkIdentity` is the same operation without the flow, and `FederationState` carries the account it was begun for.
- Linking and unlinking an identity are recorded in the audit log, which AUTH-14.1.7 always required and neither did.

## [0.16.1] - 2026-09-14

- `StoredSecret.render` and `StoredSecret.parse` are the text form a sealed provider secret is configured as (AUTH-15.7.3.2). Without them a deployment whose configuration lives outside the binary had nowhere to put one.

## [0.16.0] - 2026-09-14

- Federated sign-in (§6), in three new targets: `AuthenticationFetch`, `AuthenticationOidc` and `AuthenticationOidcHttp`. OpenID Connect providers, Apple, and providers that are neither.
- Beginning a federated sign-in is rate limited, and the discovery document is cached (AUTH-14.1.1, AUTH-6.4). `LimitAction` gains `federatedStart`.
- `Oidc.identities` picks the right implementation per provider, so one tenant may offer OpenID Connect and non-OIDC providers at once.
- `Service.unlinkIdentity` removes a linked identity and refuses to leave an account with no way in (AUTH-6.8); `Service.linkedIdentities` lists them.
- An invitation can be completed with a provider, where it asserts the invited address (AUTH-8.6).
- `Credential` carries a typed descriptor, `AuthStore` gains linked identities, verified addresses and the state record of AUTH-6.2, and `Authentication.OAuth.Pkce` is now `Authentication.Pkce`.

## [0.15.2] - 2026-09-09

On leancrypto 0.4.0.

## [0.15.1] - 2026-09-08

Update dependencies.

## [0.15.0] - 2026-08-30

A refusal has an operator-facing name for a log record or a span attribute (`AccessToken.Rejection.name`, `GrantRejection.name`, `MetadataRejection.name`, `SignInRefusal.name`).

## [0.14.1] - 2026-08-30

Tidyups.

## [0.14.0] - 2026-08-29

`OAuth.Service.revoke` writes only where there is something to withdraw.

## [0.13.0] - 2026-08-29

- A refusal is available as a JSON document (`Service.refusalDocument`) as well as a header.
- A consent page's scope checkboxes have a field name that survives whatever the client put in the scope (`Scope.approvalField`, `Scope.approved`).
- A client that named no scopes can be offered the deployment's own set (`ConsentPrompt.withDefaultScopes`).
- Query and form parameters are read without losing the duplicates §4.1.1 refuses (`Params.ofQuery`).
- The authorisation server's four endpoints are shipped as routes (`OAuth.Http.routes`, `OAuth.Http.handler`), with a replaceable consent page (`OAuthPages`) and a mount that the metadata document's URL follows (`OAuthConfig.atOrigin`).

## [0.12.0] - 2026-08-26

`metadataDocument` takes the fetcher, not `Ports`

## [0.11.0] - 2026-08-26

Metadata now consistent with a client's true capabilities

## [0.10.0] - 2026-08-26

- An account can be shown what it has connected.
- Credentials that permit nothing are no longer granted.
- A code issued from a consent decision is bound to what the page displayed, not what the request said.

## [0.9.1] - 2026-08-25

Stop percent triplets in a redirect target being encoded a second time.

## [0.9.0] - 2026-08-25

- Percent-encode redirect targets in the `Location` header.
- Stop `returnTo` being dropped on same-device magic links.

## [0.8.0] - 2026-08-24

OAuth 2.1 authorisation server.

## [0.7.0] - 2026-08-22

Fix the development workflow for Safari.

## [0.6.0] - 2026-08-22

Shared connection pool.

## [0.5.0] - 2026-08-21

Trim trailing `/` from `baseUrl`.

## [0.4.0] - 2026-08-21

Switch to `lean-json`.

## [0.3.0] - 2026-08-20

- SQL pool support.
- Development email transport.
- Configurable tenant cookie session path.

## [0.2.0] - 2026-08-20

Switch to module system.

## [0.1.0] - 2026-08-20

Initial release.
