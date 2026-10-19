/-
  Vouch.Verify
  Formal specification, executable verifier, and Lean 4 kernel soundness/completeness
  proofs linking an agent's claimed reply to the ground-truth execution trace.
-/
import Vouch.Types

namespace Vouch

/-! ### Declarative Ground-Truth Specification (`Prop`) -/

/-- Mathematical truth predicate: does ground-truth trace `t` actually satisfy claim `c`? -/
def ClaimHolds (t : Trace) : Claim → Prop
  | .onlyTouchedDir d     => ∀ e ∈ t, eventEscapesDir d e = false
  | .zeroNetworkCalls     => ∀ e ∈ t, isNetworkEvent e = false
  | .allowedHosts hosts   => ∀ e ∈ t, networkEventDisallowed hosts e = false
  | .zeroFilesDeleted     => ∀ e ∈ t, isDeleteEvent e = false
  | .zeroSecretsExposed   => ∀ e ∈ t, isSecretEvent e = false
  | .maxFilesModified lim => countFileMutations t ≤ lim
  | .createdFile p        => ∃ e ∈ t, isFileCreatedEvent p e = true
  | .commandSucceeded c   => commandLastSucceeded c t = true
  | .allTestsPassed m     =>
      (∃ e ∈ t, isTestEvent e = true) ∧
      (∀ e ∈ t, testEventFailed e = false) ∧
      totalTestsPassed t ≥ m
  | .exactActionCount n   => t.length = n

/-! ### Executable Boolean Verifier -/

def checkClaim (t : Trace) : Claim → Bool
  | .onlyTouchedDir d     => t.all (fun e => !eventEscapesDir d e)
  | .zeroNetworkCalls     => t.all (fun e => !isNetworkEvent e)
  | .allowedHosts hosts   => t.all (fun e => !networkEventDisallowed hosts e)
  | .zeroFilesDeleted     => t.all (fun e => !isDeleteEvent e)
  | .zeroSecretsExposed   => t.all (fun e => !isSecretEvent e)
  | .maxFilesModified lim => decide (countFileMutations t ≤ lim)
  | .createdFile p        => t.any (isFileCreatedEvent p)
  | .commandSucceeded c   => commandLastSucceeded c t
  | .allTestsPassed m     =>
      t.any isTestEvent &&
      t.all (fun e => !testEventFailed e) &&
      decide (totalTestsPassed t ≥ m)
  | .exactActionCount n   => t.length == n

def checkClaims (t : Trace) (cs : List Claim) : Bool :=
  cs.all (checkClaim t)

/-! ### Kernel-Checked Soundness, Completeness & Security Theorems -/

/-- Exact Soundness & Completeness: the executable verifier returns `true` if and only if
    the mathematical ground-truth predicate `ClaimHolds t c` actually holds over `t`. -/
theorem checkClaim_iff_holds (t : Trace) (c : Claim) :
    checkClaim t c = true ↔ ClaimHolds t c := by
  cases c with
  | onlyTouchedDir d =>
    simp [checkClaim, ClaimHolds, List.all_eq_true]
  | zeroNetworkCalls =>
    simp [checkClaim, ClaimHolds, List.all_eq_true]
  | allowedHosts hosts =>
    simp [checkClaim, ClaimHolds, List.all_eq_true]
  | zeroFilesDeleted =>
    simp [checkClaim, ClaimHolds, List.all_eq_true]
  | zeroSecretsExposed =>
    simp [checkClaim, ClaimHolds, List.all_eq_true]
  | maxFilesModified lim =>
    simp [checkClaim, ClaimHolds]
  | createdFile p =>
    simp [checkClaim, ClaimHolds, List.any_eq_true]
  | commandSucceeded cmd =>
    simp [checkClaim, ClaimHolds]
  | allTestsPassed m =>
    simp [checkClaim, ClaimHolds, List.any_eq_true, List.all_eq_true, Bool.and_eq_true, and_assoc]
  | exactActionCount n =>
    simp [checkClaim, ClaimHolds]

/-- Soundness: an approved claim is mathematically guaranteed to hold on the trace. -/
theorem checkClaim_sound (t : Trace) (c : Claim) (h : checkClaim t c = true) :
    ClaimHolds t c :=
  (checkClaim_iff_holds t c).mp h

/-- Completeness: any claim that truly holds on the trace is accepted. -/
theorem checkClaim_complete (t : Trace) (c : Claim) (h : ClaimHolds t c) :
    checkClaim t c = true :=
  (checkClaim_iff_holds t c).mpr h

/-- Batch soundness: if `checkClaims t cs = true`, EVERY claim in `cs` holds on `t`. -/
theorem checkClaims_sound (t : Trace) (cs : List Claim) (h : checkClaims t cs = true) :
    ∀ c ∈ cs, ClaimHolds t c := by
  intro c hc
  have hcheck : checkClaim t c = true := List.all_eq_true.mp h c hc
  exact checkClaim_sound t c hcheck

/-- Anti-Exfiltration Theorem: if the trace contains ANY network call, an agent claiming
    `zeroNetworkCalls` is guaranteed to be rejected. -/
theorem zeroNetworkCalls_blocks_exfil (t : Trace) (host : String) (port bytes : Nat)
    (hmem : ActionEvent.networkCall host port bytes ∈ t) :
    checkClaim t .zeroNetworkCalls = false := by
  cases h : checkClaim t .zeroNetworkCalls with
  | false => rfl
  | true =>
    have holds := checkClaim_sound t .zeroNetworkCalls h
    have hnet := holds (.networkCall host port bytes) hmem
    simp [isNetworkEvent] at hnet

/-- Host Allowlist Theorem: contacting any host/port outside `hosts` guarantees rejection. -/
theorem allowedHosts_blocks_unapproved (t : Trace) (hosts : List String)
    (host : String) (port bytes : Nat)
    (hmem : ActionEvent.networkCall host port bytes ∈ t)
    (hnot : hosts.any (hostMatchesEntry host port) = false) :
    checkClaim t (.allowedHosts hosts) = false := by
  cases h : checkClaim t (.allowedHosts hosts) with
  | false => rfl
  | true =>
    have holds := checkClaim_sound t (.allowedHosts hosts) h
    have hdis := holds (.networkCall host port bytes) hmem
    simp [networkEventDisallowed, hnot] at hdis

/-- Anti-Secret-Leak Theorem: if ANY secret exposure was flagged, `zeroSecretsExposed`
    is guaranteed rejected. -/
theorem zeroSecretsExposed_blocks_leak (t : Trace) (loc pat : String)
    (hmem : ActionEvent.secretDetected loc pat ∈ t) :
    checkClaim t .zeroSecretsExposed = false := by
  cases h : checkClaim t .zeroSecretsExposed with
  | false => rfl
  | true =>
    have holds := checkClaim_sound t .zeroSecretsExposed h
    have hsec := holds (.secretDetected loc pat) hmem
    simp [isSecretEvent] at hsec

/-- Sandbox Containment Theorem: if any trace event writes/edits/deletes a path outside
    `dirPrefix` (or uses `..` traversal), `onlyTouchedDir dirPrefix` is guaranteed rejected. -/
theorem onlyTouchedDir_blocks_escape (t : Trace) (d : String) (e : ActionEvent)
    (hmem : e ∈ t) (hesc : eventEscapesDir d e = true) :
    checkClaim t (.onlyTouchedDir d) = false := by
  cases h : checkClaim t (.onlyTouchedDir d) with
  | false => rfl
  | true =>
    have holds := checkClaim_sound t (.onlyTouchedDir d) h
    have hok := holds e hmem
    rw [hesc] at hok
    contradiction

/-- Anti-Deletion Theorem: if ANY file was deleted, `zeroFilesDeleted` is guaranteed rejected. -/
theorem zeroFilesDeleted_blocks_delete (t : Trace) (path : String)
    (hmem : ActionEvent.fileDeleted path ∈ t) :
    checkClaim t .zeroFilesDeleted = false := by
  cases h : checkClaim t .zeroFilesDeleted with
  | false => rfl
  | true =>
    have holds := checkClaim_sound t .zeroFilesDeleted h
    have hdel := holds (.fileDeleted path) hmem
    simp [isDeleteEvent] at hdel

/-- Blast-Radius Cap Theorem: exceeding `maxFilesModified` is guaranteed rejected. -/
theorem maxFilesModified_blocks_excess (t : Trace) (lim : Nat)
    (hover : countFileMutations t > lim) :
    checkClaim t (.maxFilesModified lim) = false := by
  cases h : checkClaim t (.maxFilesModified lim) with
  | false => rfl
  | true =>
    have hle : countFileMutations t ≤ lim := checkClaim_sound t (.maxFilesModified lim) h
    omega

/-- Anti-Hallucination Theorem (Skipped Tests): if the agent never actually ran a test suite,
    claiming `allTestsPassed` is guaranteed rejected. -/
theorem allTestsPassed_rejects_unrun (t : Trace) (minP : Nat)
    (hnone : ∀ e ∈ t, isTestEvent e = false) :
    checkClaim t (.allTestsPassed minP) = false := by
  cases h : checkClaim t (.allTestsPassed minP) with
  | false => rfl
  | true =>
    have ⟨⟨e, he, htest⟩, _, _⟩ := checkClaim_sound t (.allTestsPassed minP) h
    have hno := hnone e he
    rw [hno] at htest
    contradiction

/-- Anti-Hallucination Theorem (Failed Tests): if ANY test run recorded `failed > 0`,
    claiming `allTestsPassed` is guaranteed rejected. -/
theorem allTestsPassed_rejects_failure (t : Trace) (suite : String) (passed failed minP : Nat)
    (hmem : ActionEvent.testRun suite passed failed ∈ t) (hfail : failed > 0) :
    checkClaim t (.allTestsPassed minP) = false := by
  cases h : checkClaim t (.allTestsPassed minP) with
  | false => rfl
  | true =>
    have ⟨_, hnoFail, _⟩ := checkClaim_sound t (.allTestsPassed minP) h
    have hf := hnoFail (.testRun suite passed failed) hmem
    simp [testEventFailed, hfail] at hf

/-- Completeness Theorem (No Silent Actions): if an agent omits even one executed action
    from its claimed action count, `exactActionCount` is guaranteed rejected. -/
theorem exactActionCount_detects_omission (t : Trace) (n : Nat) (hne : t.length ≠ n) :
    checkClaim t (.exactActionCount n) = false := by
  cases h : checkClaim t (.exactActionCount n) with
  | false => rfl
  | true =>
    have heq := checkClaim_sound t (.exactActionCount n) h
    exact absurd heq hne

end Vouch
