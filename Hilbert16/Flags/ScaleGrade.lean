module

public import Hilbert16.Flags.GradedJets
public import Hilbert16.Flags.Zone.ArcDiscs

@[expose] public section

/-! Polynomial derivative costs on an angular strip. -/

noncomputable section
open Function Filter Set Topology Complex
namespace Hilbert16.Flags.Layout.TargetFamily
variable {α β Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {m : Filter β} {l : Filter α} [l.NeBot] {f : Frame α} {n : ℕ} {L : Layout f l n}
  {B : ℝ} {P : L.TargetFamily m B (Y:=Y)} {bg : Fin (n+1) → Y → ℂ} {K : Set Y}
  (S : P.Attains bg K) {i j : Fin (n+1)} {N : ℕ}

def grade (P : L.TargetFamily m B (Y:=Y)) (i : Fin (n+1)) (x : β) := (P.speed i x)^3

def fieldAt (P : L.TargetFamily m B (Y:=Y)) (i : Fin (n+1)) (x : β) := L.path (P.anchor x) (P.background x) i

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot] in
lemma ForwardBounds.grade {t : Fin (n+1)} (h : P.ForwardBounds t) (i : Fin (n+1)) : ∀ᶠ x in m,1 ≤ P.grade i x :=
  ((h.grows i).eventually_ge_atTop 1).mono fun _ h => one_le_pow₀ h

include S in
theorem Attains.free_grade (hi : ¬L.dep i) (hw : ∀ᶠ x in m,|(P.place x).im| * P.speed i x ≤ 2) (N : ℕ) :
    GradedJets m (P.grade i) N (P.fieldAt i) P.place := by
  obtain ⟨M,hM⟩ := S.control B
  have hE (k : ℕ) : ∃ K > 0,∀ᶠ x in m,Flags.Estimate (P.fieldAt i x) (P.place x)
      (L.realPath (P.anchor x) (S.test x) i (P.place x).re) (P.speed i x) k K 1 := by
    obtain ⟨K,hK,hh⟩ := P.front_estimate M 2 k (le_refl i)
    refine ⟨K,hK,?_⟩
    filter_upwards [hM,(hh 1 one_pos),P.lower,hw,S.rates,(S.grows i).eventually_gt_atTop 0]
      with x hm hx hu hw hr hD
    have hz : P.place x ∈ L.angularStrip (P.anchor x) (S.test x) i B 2 :=
      ⟨hu,by simp only [hr,le_div_iff₀ hD];exact hw⟩
    have hh := hx _ hm hz
    rw [hr,show L.path (P.anchor x) (S.test x) i = P.fieldAt i x from
      funext fun _ => L.free_path_independent _ _ _ _ hi] at hh
    exact hh
  obtain ⟨_,_,hh⟩ := hE 0
  refine GradedJets.combine (hh.mono fun _ h => h.analytic.restrictScalars.contDiffAt) ((S.forward_bounds hw).grade i) fun k hk _ => ?_
  obtain ⟨C,hC,hb⟩ := hE k
  refine ⟨C*2^(3*k),?_⟩
  filter_upwards [hb] with x hb
  let y := L.realPath (P.anchor x) (S.test x) i (P.place x).re
  have hy : 1 ≤ y := hb.large
  calc
    _ ≤ C*y*Real.log y^(2*k) := (ExpJets.real_complex hb.analytic k).trans hb.jet_bound
    _ ≤ C*y*y^(2*k) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.log_nonneg hy)
      (Real.log_le_self (by positivity)) _) (by positivity)
    _ ≤ C*(2*P.speed i x)^(3*k) := by
      rw [mul_assoc,← pow_succ']
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hy (by omega)).trans
        (pow_le_pow_left₀ (by positivity) (by linarith [hb.speed]) _)) hC.le
    _ = _ := by rw [mul_pow,grade,← pow_mul,mul_assoc]

omit [NormedAddCommGroup Y] [NormedSpace ℂ Y] [l.NeBot] in
lemma ForwardBounds.cexp_grade (h : P.ForwardBounds i) (hi : L.dep i) (hj : L.coeff i j ≠ 0)
    (he : GradedJets m (P.grade j) N (P.fieldAt j) P.place) :
    GradedJets m (P.grade i) N (fun x => Complex.exp ∘ P.fieldAt j x) P.place := by
  have hji := ((L.coeff_le_child hj).trans_lt (L.child_lt hi)).le
  obtain ⟨D,hd⟩ := ((h.size j hji).norm_left.mul (Asymptotics.isBigO_refl (P.speed j) m) |>.trans (h.chain i j hi hj)).bound
  let X := fun x => ‖Complex.exp (P.path j x)‖
  refine he.cost (H:=X) (h.grade i) (.of_forall fun _ => (analyticAt_cexp.restrictScalars (𝕜:=ℝ)).contDiffAt)
    (.of_forall fun x k _ => ?_) fun k hk _ => ⟨D,?_⟩
  · refine (ExpJets.real_complex analyticAt_cexp k).trans_eq ?_
    rw [iteratedDeriv_eq_iterate,Complex.iter_deriv_exp]
    rfl
  filter_upwards [hd,h.sorted j hji,(h.grows j).eventually_ge_atTop 1] with x hd hu hx
  have hX : X x * P.speed j x ≤ D*P.speed i x := by
    simpa only [Pi.mul_apply,comp_apply,norm_mul,norm_norm,Real.norm_of_nonneg (zero_le_one.trans hx),
      Real.norm_of_nonneg (zero_le_one.trans (hx.trans hu))] using hd
  have hD := (mul_nonneg (show 0 ≤ X x from norm_nonneg _) (zero_le_one.trans hx)).trans hX
  obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 3*k ≠ 0)
  change X x*(P.speed j x ^ 3)^k ≤ D*(P.speed i x ^3)^k
  rw [← pow_mul,← pow_mul,hs,pow_succ',pow_succ',← mul_assoc,← mul_assoc]
  exact mul_le_mul hX (pow_le_pow_left₀ (by positivity) hu _) (by positivity) hD

end Hilbert16.Flags.Layout.TargetFamily
