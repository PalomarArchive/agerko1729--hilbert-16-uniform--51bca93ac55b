module

public import Hilbert16.Flags.Zone.Budget

@[expose] public section

/-! Exponentially small changes in background preserve all the
lower coordinates. For a dependent higher coordinate with a
lower child they preserve the logarithm. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.TargetFamily
open Expansion
variable {α β Y Z : Type} {l : Filter α} {m s e : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {B C : ℝ} {i j : Fin (n+1)}
  (P : L.TargetFamily m B (Y:=Y)) (Q : L.TargetFamily s C (Y:=Z))

structure TinyMove (e : Filter β) (i : Fin (n+1)) : Prop where
  anchor : Q.anchor = P.anchor
  place : Q.place = P.place
  gap : ∀ j,L.dep j → L.child j ≤ i → Decays e (height i ∘ P.point)
    (fun x => Q.background x j (Q.place x) - P.background x j (P.place x))

variable {P Q} (h : P.TinyMove Q e i) (S : P.CoordinateBudget e i)
include h S
namespace TinyMove
local notation "V" => height i ∘ P.point

private lemma dependent (hj : L.dep j) (hc : L.child j ≤ i)
    (hd : ∀ k ≤ L.child j,Decays e V (fun x => (Q.point x).1 k-(P.point x).1 k)) :
    Decays e V (Q.path j - P.path j) := by
  have hv := (S.large i le_rfl).eventually_ge_atTop 0
  have he (k) : Decays e V (fun x => ((Q.point x).1 k-(P.point x).1 k) * (L.coeff j k:ℂ)) := by
    by_cases ht : L.coeff j k = 0
    · simp only [ht,Complex.ofReal_zero,mul_zero]
      exact ⟨1,one_pos,0,.of_forall fun _ => by simp only [norm_zero];positivity⟩
    have hb : Expansion.Bounded e (fun _ => (L.coeff j k:ℂ)) := ⟨_,.of_forall fun _ => le_rfl⟩
    exact (hd k (L.coeff_le_child ht)).mul_subexponential (hb.subexp hv)
  have ht := (Decays.sum (s:=Finset.univ) (fun k _ => he k) hv).add (h.gap j hj hc) hv
  refine Eq.mp (congrArg (Decays e V) ?_) ht
  funext x
  simp only [Pi.sub_apply,Pi.add_apply,Finset.sum_apply,path,point]
  rw [L.path_rule (Q.anchor x) (Q.background x) j,L.path_rule (P.anchor x) (P.background x) j]
  simp only [rule,hj,ite_true,mul_comm _ (L.coeff j _:ℂ),mul_sub,Finset.sum_sub_distrib]
  abel

theorem lower (hj : j ≤ i) : Decays e V (fun x => (Q.point x).1 j - (P.point x).1 j) := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases ht : L.dep j
    · have hc := L.child_lt ht
      have hd := h.dependent S ht (hc.le.trans hj) (fun k hk => ih k (hk.trans_lt hc) ((hk.trans hc.le).trans hj))
      have hE := (hd.exp_sub_one (S.large i le_rfl)).mul_subexponential (S.growth j hj)
      refine Eq.mp (congrArg (Decays e V) ?_) hE
      funext x
      change (Complex.exp (Q.path j x - P.path j x)-1)*Complex.exp (P.path j x) = Complex.exp _ - Complex.exp _
      rw [sub_mul,← Complex.exp_add,sub_add_cancel,one_mul]
      rfl
    refine ⟨1,one_pos,0,.of_forall fun x => ?_⟩
    change ‖Complex.exp (Q.path j x) - Complex.exp (P.path j x)‖ ≤ _
    rw [path,path,h.anchor,h.place,L.free_path_independent _ (Q.background x) (P.background x) _ ht,sub_self,norm_zero]
    positivity

theorem log_decay (hj : L.dep j) (hc : L.child j ≤ i) : Decays e V (Q.path j - P.path j) :=
  h.dependent S hj hc (fun _ hk => h.lower S (hk.trans hc))

end TinyMove
end Hilbert16.Flags.Layout.TargetFamily
