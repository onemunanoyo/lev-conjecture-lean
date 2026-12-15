import CollisionBridge
import Rough
import Mathlib.Tactic

open Finset
namespace LevSpec
universe u
variable (G : Type u) [Fintype G] [AddCommGroup G] [DecidableEq G]

theorem normalize_relative (n a d : ℝ) (k : ℕ) (hn : n ≠ 0) :
    n^(k+1) * (a/d/n) - 1 = n^k * (a/d - 1/n^k) := by
  rw [mul_sub, ← mul_div_assoc _ 1, mul_one, div_self (pow_ne_zero k hn)]
  rw [pow_succ, mul_assoc, ← mul_div_assoc n (a/d) n, mul_div_cancel_left₀ _ hn]

theorem relative_sorted {k : ℕ} (s : Finset (Fin (Fintype.card G))) (hs : s.card = k+1) :
    LevLimit.relative (prefixSum G) (k+1) s =
      (Fintype.card G : ℝ)^k *
        (((univ.filter (fun π : Ordering G => ∃ y, ∀ i : Fin (k+1),
          prefixSum G π (s.orderEmbOfFin hs i) = y)).card : ℝ) /
          (Fintype.card (Ordering G) : ℝ) - 1/(Fintype.card G : ℝ)^k) := by
  unfold LevLimit.relative
  rw [collision_count_sorted G s hs]
  exact normalize_relative _ _ _ _ (by positivity)

theorem rough_relative {k : ℕ} (s : Finset (Fin (Fintype.card G))) (hs : s.card = k+1) :
    |LevLimit.relative (prefixSum G) (k+1) s| ≤ ((k+1 : ℕ)^k : ℝ) + 1 := by
  have hone : (Fintype.card G : ℝ)^k * (1/(Fintype.card G : ℝ)^k) = 1 := by
    rw [← mul_div_assoc, mul_one, div_self (by positivity)]
  rw [relative_sorted G s hs, mul_sub, hone]
  have h := LevAtoms.rough_collision (G := G) (s.orderEmbOfFin hs) (s.orderEmbOfFin hs).strictMono
  have ho : 0 < (Fintype.card (Ordering G) : ℝ) := by
    have : Nonempty (Ordering G) := ⟨(Fintype.equivFin G).symm⟩
    exact_mod_cast Fintype.card_pos
  have hreal := (show
      ((univ.filter fun π : Ordering G => ∃ y, ∀ i : Fin (k+1),
          prefixSum G π (s.orderEmbOfFin hs i) = y).card : ℝ) * (Fintype.card G : ℝ)^k ≤
        (Fintype.card (Ordering G) : ℝ) * ((k+1 : ℕ)^k : ℝ) by exact_mod_cast h)
  rw [← mul_div_assoc]
  have hle : (Fintype.card G : ℝ)^k *
        ((univ.filter fun π : Ordering G => ∃ y, ∀ i : Fin (k+1),
          prefixSum G π (s.orderEmbOfFin hs i) = y).card : ℝ) /
        (Fintype.card (Ordering G) : ℝ) ≤ ((k+1 : ℕ)^k : ℝ) := by
    apply (div_le_iff₀ ho).2
    simpa [mul_comm] using hreal
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hnon : 0 ≤ (Fintype.card G : ℝ)^k *
        ((univ.filter fun π : Ordering G => ∃ y, ∀ i : Fin (k+1),
          prefixSum G π (s.orderEmbOfFin hs i) = y).card : ℝ) /
        (Fintype.card (Ordering G) : ℝ) := by positivity
    linarith [show 0 ≤ ((k+1 : ℕ)^k : ℝ) by positivity]
  · linarith

#print axioms relative_sorted
#print axioms rough_relative
end LevSpec
