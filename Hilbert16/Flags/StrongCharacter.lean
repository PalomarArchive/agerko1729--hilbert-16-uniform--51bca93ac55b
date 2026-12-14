module

public import Hilbert16.Flags.StrongSolve

@[expose] public section

/-! A displacement of a positive flag monomial changes only its analytic factor. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α : Type*} {Y : Type} {l : Filter α} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {bg : Fin (n+1) → Y → ℂ} {y : Y} {e : Exponent (n+1)}

def powerFn (e : Exponent (n+1)) : Point n Y → ℂ :=
  Generated.character (fun i x => x.1 (down le_rfl i)) (.ofAdd e)

variable [NormedAddCommGroup Y] [NormedSpace ℂ Y]

lemma analytic_powerFn (x : Point n Y) (e : Exponent (n+1)) : AnalyticAt ℂ (powerFn e) x := by
  change AnalyticAt ℂ (fun z : Point n Y => Complex.exp (-∑ i, (ofLex e i:ℂ)*z.1 (down le_rfl i))) x
  refine (Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul ?_).neg.cexp
  exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (down le_rfl i)).analyticAt _).comp analyticAt_fst

omit [NormedSpace ℂ Y] in
lemma shift_powerFn (x : Point n (Y × Point n Y)) (e : Exponent (n+1)) :
    powerFn e (shiftPoint x) = powerFn e x * powerFn e x.2.2 := by
  change Complex.exp (-∑ i, ofLex e i • (x.1 (down le_rfl i) + x.2.2.1 (down le_rfl i))) = _
  simp only [smul_add,Finset.sum_add_distrib,neg_add,Complex.exp_add]
  rfl

lemma StrongValue.power [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] (he : 0 < e) :
    L.StrongValue bg y (powerFn e) 0 := by
  let a : Y × Point n Y → ℂ := powerFn e ∘ Prod.snd
  let D : Tree n (Y × Point n Y) (n+1) := Tree.atom le_rfl e a
  have hd : L.Family (liftBG bg (Point n Y)) univ D :=
    Family.atom he.le (fun _ _ => (analytic_powerFn _ _).comp analyticAt_snd)
  refine ⟨D,⟨univ,univ_mem,hd⟩,Eventually.of_forall ?_,?_⟩
  · intro x
    rw [show D = _ from rfl,Tree.atom_root,Tree.atomFn,comp_apply,shift_powerFn]
    rfl
  simp [D,Tree.center_atom,he.ne]

end Hilbert16.Flags.Layout

