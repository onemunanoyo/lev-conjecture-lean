import Inversion
import Gaps

namespace LevAtoms
open Finset
open scoped Classical

/-- The uniform probability that k+1 selected positive prefixes agree.
No endpoint excluded: the last selected length may equal the group order. -/
theorem long_collision (G : Type*) [Fintype G] [AddCommGroup G] [DecidableEq G]
    {k : ℕ} (m : ℕ) (hm : 16 * m ≤ Fintype.card G)
    (f : Fin (k+1) → Fin (Fintype.card G)) (hf : StrictMono f)
    (h0 : m ≤ (f 0).val + 1)
    (hg : ∀ i : Fin k, m ≤ (f i.succ).val - (f i.castSucc).val) :
    |((univ.filter (fun a : LevSpec.Ordering G =>
        ∃ y, ∀ i, LevSpec.prefixSum G a (f i) = y)).card : ℝ) /
      Fintype.card (LevSpec.Ordering G) - 1 / (Fintype.card G : ℝ)^k| ≤
        (6/7 : ℝ)^m := by
  letI : Nonempty (Fin (Fintype.card G) ≃ G) := ⟨(Fintype.equivFin G).symm⟩
  have h := LevSwap.long_probability m hm (rest f) (gap f) (fun _ => (0 : G))
      (h0.trans (rest_card f hf)) (by simpa only [gap_card] using hg)
      (gap_disjoint f hf) (rest_disjoint f)
  have eq : (univ.filter (fun a : LevSpec.Ordering G =>
      ∃ y, ∀ i, LevSpec.prefixSum G a (f i) = y)) =
      (univ.filter fun π : Fin (Fintype.card G) ≃ G => ∀ i : Fin k, ∑ t ∈ gap f i, π t = 0) := by
    ext a; simp only [mem_filter, mem_univ, collision_iff f hf]
  rw [eq]
  rw [Fintype.card_fin] at h
  convert h using 1
  congr 10

#print axioms long_collision
end LevAtoms
