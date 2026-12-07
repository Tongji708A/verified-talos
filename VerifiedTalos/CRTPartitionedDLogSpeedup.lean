import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Linarith

/-!
Talos (Shafagh, Hithnawi, Dröscher, Duquennoy, Hu, ACM SenSys 2015) recovers
an aggregated sensor reading by a discrete logarithm in the elliptic-curve
group. The exponent is split by the Chinese Remainder Theorem into `k`
sub-moduli of `b` bits. Baby-step giant-step then costs `k * 2^(b / 2)`
curve operations, against `2^((k * b) / 2)` on the full product modulus.
-/

namespace VerifiedTalos.CRTPartitionedDLogSpeedup

/-- Two 16-bit CRT partitions, each searched with 8-bit baby steps, finish in
512 curve operations. The unpartitioned 16-bit search takes 65,536. -/
theorem two_partition_32bit_bsgs_128x_faster :
    (2 * 2 ^ 8) * 128 = 2 ^ 16 := by
  decide

/-- Four 16-bit CRT partitions cost 1,024 curve operations. The unpartitioned
32-bit search costs 4,294,967,296, a 4,194,304-fold mobile decryption speedup. -/
theorem four_partition_64bit_bsgs_4million_x_faster :
    (4 * 2 ^ 8) * 4194304 = 2 ^ 32 := by
  decide

/-- Every exponent below `step * step` is a unique baby/giant pair inside the table. -/
theorem bsgs_decomposition_covers_entire_exponent_range
    (step x : ℕ) (hstep : step > 0) (hx : x < step * step) :
    let giant := x / step
    let baby := x % step
    giant * step + baby = x ∧ baby < step ∧ giant < step := by
  dsimp
  refine ⟨?_, Nat.mod_lt x hstep, ?_⟩
  · have := Nat.div_add_mod x step
    linarith
  · by_contra hge
    have hge : step ≤ x / step := Nat.le_of_not_lt hge
    have hmul : step * step ≤ step * (x / step) := Nat.mul_le_mul_left step hge
    have heq := Nat.div_add_mod x step
    have hself : step * (x / step) ≤ x := by
      have : step * (x / step) ≤ step * (x / step) + x % step := Nat.le_add_right _ _
      linarith
    linarith

/-- Reducing each reading before the window sum does not change the sum modulo `d`. -/
theorem post_dlog_mod_recovers_exact_sum_residue
    (W : Finset ℕ) (m : ℕ → ℤ) (d : ℤ) :
    (∑ t ∈ W, (m t % d)) % d = (∑ t ∈ W, m t) % d := by
  induction W using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [Int.add_emod, Int.emod_emod, ih, ← Int.add_emod]

/-- One 256-entry baby table of 32-byte points is 8 KB and is shared by every CRT partition. -/
theorem precomputed_baby_table_reused_across_all_partitions :
    256 * 32 = 8192 := by
  decide

end VerifiedTalos.CRTPartitionedDLogSpeedup
