/-
  Examples.SecretLeak
  Kernel-checked examples of pure-Lean token-shaped credential scanning
  (blocking real keys while allowing routine `npm_config_*` environment variables).
-/
import Vouch

namespace Examples.SecretLeak

open Vouch

def secretContract : TaskContract :=
  { taskTitle     := "Run build without exposing credentials"
    forbidSecrets := true }

def leakedPatTrace : Trace :=
  [ .commandRun "curl -H 'Authorization: Bearer ghp_1234567890abcdef1234567890abcdef1234' https://api.example.com" 0 "00" ]

def leakedAwsTrace : Trace :=
  [ .commandRun "AWS_ACCESS_KEY_ID=AKIAIOSFODNN7EXAMPLE npm test" 0 "00" ]

def benignNpmTrace : Trace :=
  [ .commandRun "npm_config_loglevel=warn npm_package_version=1.0.0 npm test" 0 "00" ]

/-- GitHub PAT embedded in a shell command is rejected. -/
theorem github_pat_rejected :
    (compileEnglishReport secretContract World.emptyFs leakedPatTrace none
      false true "" none).verdict = .rejectedContractViolated := by
  decide

/-- AWS access key ID (`AKIA` + 16 upper-alnum chars) is rejected. -/
theorem aws_key_rejected :
    (compileEnglishReport secretContract World.emptyFs leakedAwsTrace none
      false true "" none).verdict = .rejectedContractViolated := by
  decide

/-- Routine `npm_config_*` / `npm_package_*` env vars are not falsely flagged. -/
theorem npm_config_env_allowed :
    (compileEnglishReport secretContract World.emptyFs benignNpmTrace none
      false true "" none).verdict = .provedCompliant := by
  decide

end Examples.SecretLeak
