import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.SuccPred
import Mathlib.Tactic

namespace LevBad

/-- Removing one slot and storing a small parameter bounds any event for
which the slot can then be recovered. This counts all functions, not
just strictly increasing tuples, hence is a valid upper bound for both. -/
theorem card_parameter {n k m : ℕ} (p : Fin (k+1))
    (P : (Fin (k+1) → Fin n) → Prop) [DecidablePred P]
    (small : {f // P f} → Fin m)
    (recover : ∀ (f g : {f // P f}), small f = small g →
      (∀ i : Fin k, f.1 (p.succAbove i) = g.1 (p.succAbove i)) →
      f.1 p = g.1 p) :
    Fintype.card {f // P f} ≤ m * n^k := by
  let enc : {f // P f} → Fin m × (Fin k → Fin n) :=
    fun f => (small f, fun i => f.1 (p.succAbove i))
  have hinj : Function.Injective enc := by
    intro f g he
    have hs : small f = small g := congrArg Prod.fst he
    have hrest (i : Fin k) : f.1 (p.succAbove i) = g.1 (p.succAbove i) :=
      congrFun (congrArg Prod.snd he) i
    apply Subtype.ext
    funext i
    by_cases hi : i = p
    · subst i
      exact recover f g hs hrest
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
      exact hrest j
  simpa using Fintype.card_le_of_injective enc hinj

/-- One specified ordered gap shorter than m. Both endpoint scopes
can use card_parameter directly by recording the offset from the endpoint. -/
theorem shortGapCard {n k m : ℕ} (p q : Fin (k+1)) (hne : q ≠ p) :
    Fintype.card {f : Fin (k+1) → Fin n //
      (f q).val ≤ (f p).val ∧ (f p).val - (f q).val < m} ≤ m * n^k := by
  apply card_parameter p _ (fun f => ⟨(f.1 p).val - (f.1 q).val, f.2.2⟩)
  intro f g hs hrest
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
  have hq : f.1 q = g.1 q := by simpa [hi] using hrest i
  have hd : (f.1 p).val - (f.1 q).val = (g.1 p).val - (g.1 q).val :=
    congrArg Fin.val hs
  have hf := f.2.1
  have hg := g.2.1
  apply Fin.ext
  rw [hq] at hd hf
  omega

#print axioms card_parameter
#print axioms shortGapCard
end LevBad
