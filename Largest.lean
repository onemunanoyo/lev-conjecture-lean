import Atoms
import Mathlib.Data.Fin.SuccPred
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

namespace LevAtoms
attribute [local instance high] Fintype.decidableForallFintype
open Finset
variable {I G : Type*} [Fintype I] [Fintype G] [DecidableEq I] [DecidableEq G] [AddCommGroup G]

/-- Pointwise bound on prescribed sums for any partition into k+1 nonempty blocks.
Clearing denominators, P(all sums) ≤ ((k+1)/n)^k, n = |I|. -/
theorem largest_bound {k : ℕ} (B : Fin (k+1) → Finset I) (target : Fin (k+1) → G)
    (hne : ∀ i, (B i).Nonempty)
    (hd : Pairwise fun i j => Disjoint (B i) (B j))
    (hu : univ.biUnion B = univ) :
    (univ.filter (fun a : I ≃ G => ∀ i, ∑ x ∈ B i, a x = target i)).card *
      Fintype.card I ^ k ≤ Fintype.card (I ≃ G) * (k+1)^k := by
  classical
  obtain ⟨r,_,hr⟩ := exists_max_image univ (fun i => (B i).card) univ_nonempty
  have hn : Fintype.card I ≤ (B r).card * (k+1) := by
    calc
      _ = (univ.biUnion B).card := by rw [hu, card_univ]
      _ ≤ ∑ i, (B i).card := card_biUnion_le
      _ ≤ ∑ _i : Fin (k+1), (B r).card := sum_le_sum hr
      _ = _ := by simp [Nat.mul_comm]
  have h := reserve_bound (B r) (fun i => B (r.succAbove i))
    (fun i => target (r.succAbove i)) (fun i => hne _)
    (fun _ _ hij => hd (r.succAbove_right_injective.ne hij))
    (fun i => hd (Fin.succAbove_ne r i).symm)
  rw [Fintype.card_fin] at h
  let good := univ.filter (fun a : I ≃ G => ∀ i, ∑ x ∈ B i, a x = target i)
  have hb : good.card * (B r).card ^ k ≤ Fintype.card (I ≃ G) := by
    refine le_trans (Nat.mul_le_mul (card_le_card ?_) ?_) h
    · intro a ha
      rw [mem_filter]; exact ⟨mem_univ _, fun i => (mem_filter.mp ha).2 _⟩
    · exact le_trans (Nat.pow_le_pow_left (by omega) k) (Nat.pow_sub_le_descFactorial _ _)
  calc
    _ ≤ good.card * ((B r).card * (k+1))^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn k)
    _ = good.card * (B r).card ^ k * (k+1)^k := by rw [mul_pow, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ hb

#print axioms largest_bound
end LevAtoms
