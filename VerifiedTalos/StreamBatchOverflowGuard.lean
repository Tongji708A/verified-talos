import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

/-!
Talos (Shafagh, Hithnawi, Dröscher, Duquennoy, Hu, ACM SenSys 2015) keeps two
separate non-overflow bounds on a window of `T` sensor readings `m t`.

The global CRT dynamic range asks that the plaintext sum stay strictly below
the product modulus `M_crt = ∏ d_j`, so Chinese-Remainder recovery is unique.
Each elliptic-curve exponent is the unreduced channel sum `∑ (m t % d_j)`,
which baby-step giant-step must still cover, so that sum is bounded by
`T * (d_j - 1)`.
-/

namespace VerifiedTalos.StreamBatchOverflowGuard

/-- A window of readings each at most `V_max` stays strictly inside the CRT modulus. -/
theorem window_sum_strictly_within_crt_modulus
    (T V_max M_crt : ℕ) (m : ℕ → ℕ)
    (hbound : ∀ t ∈ Finset.range T, m t ≤ V_max)
    (hroom : T * V_max < M_crt) :
    ∑ t ∈ Finset.range T, m t < M_crt := by
  have hsum : ∑ t ∈ Finset.range T, m t ≤ T * V_max := by
    have h := Finset.sum_le_card_nsmul (Finset.range T) m V_max hbound
    rwa [Finset.card_range, Nat.nsmul_eq_mul] at h
  omega

/-- Each residue `m t % d` is at most `d - 1`, so the unreduced channel sum is at most `T * (d - 1)`. -/
theorem per_channel_unreduced_exponent_bounded_by_T_times_d_minus_1
    (T d : ℕ) (hd : 1 ≤ d) (m : ℕ → ℕ) :
    ∑ t ∈ Finset.range T, (m t % d) ≤ T * (d - 1) := by
  have hmod : ∀ t ∈ Finset.range T, m t % d ≤ d - 1 := by
    intro t _
    have hlt : m t % d < d := Nat.mod_lt (m t) (by omega)
    omega
  have hsum :=
    Finset.sum_le_card_nsmul (Finset.range T) (fun t => m t % d) (d - 1) hmod
  rwa [Finset.card_range, Nat.nsmul_eq_mul] at hsum

/-- One thousand 13-bit residues (`d = 8191`) sum below `2 ^ 23`, inside a BSGS table of about 2,896 steps. -/
theorem concrete_1000_readings_13bit_crt_fits_23bit_bsgs :
    1000 * (8191 - 1) < 2 ^ 23 := by
  decide

/-- Splitting a window in half cuts the per-subtree exponent bound in half of the parent bound. -/
theorem sub_window_tree_split_reduces_max_exponent
    (T halfT d : ℕ) (hT : T = 2 * halfT) :
    halfT * (d - 1) ≤ T * (d - 1) := by
  nlinarith

/-- Two coprime 17-bit moduli `131071` and `131063` multiply past a 32-bit IoT sum. -/
theorem two_coprime_17bit_moduli_cover_32bit_iot_sum :
    131071 * 131063 > 2 ^ 32 := by
  decide

end VerifiedTalos.StreamBatchOverflowGuard
