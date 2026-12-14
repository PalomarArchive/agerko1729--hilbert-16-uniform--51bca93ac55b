module

public import Hilbert16.Transfer.Freeze.Radius
public import Hilbert16.Transfer.Gevrey.GeomJets

@[expose] public section

/-! Shifted cutoffs with a locally fixed branch and geometrically
decaying coefficients on exponential-radius balls. -/

noncomputable section
open Function Set Filter Topology Metric
namespace Hilbert16.Flags.Layout
open Transfer AnalyticSeries
variable {α β Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p)
  {ord : β × ℂ → Y} {i j : Fin (n+1)} {s : Option (Fin (n+1))} {e D K δ C : ℝ}
  {bg : Fin (n+1) → Y → ℂ} {F : Point n Y → ℂ} {V : Point n Y → ℝ} {W : Bool → ℕ → Point n Y → ℂ} {tag : Point n Y → Bool} {a : ℝ}

def RowFormula.shifted (j : Fin (n+1)) (δ a : ℝ) (tag : Point n Y → Bool)
    (V : Point n Y → ℝ) (W : Bool → ℕ → Point n Y → ℂ) : RowFormula n Y :=
  ⟨fun w => Gevrey.realize V (W (tag w)) w,fun z => Gevrey.freeze (δ*compensated j none z-a) (W (tag z))⟩

variable [m.NeBot] [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y]

theorem Moving.freeze_geometric (hj : L.dep j) (ho : i < j) (hl : L.child j ≤ i)
    (hδ : 0 < δ) (hK : 0 ≤ K) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hr : ∀ w,L.Balanced bg w → F w = (RowFormula.shifted j δ a tag V W).live (lowerPoint i w))
    (he : ∀ᶠ x in T.points 0 (T.active i e),V (lowerPoint i (T.point ord x)) = δ*compensated j none (T.point ord x)-a)
    (ht : ∀ᶠ x in T.points 0 (T.active i e),tag =ᶠ[𝓝 (lowerPoint i (T.point ord x))] fun _ => tag (T.point ord x))
    (hw : ∀ᶠ x in T.points 0 (T.active i e),∀ k < Gevrey.upper δ (compensated j none (T.point ord x)),
      Bound (W (tag (T.point ord x)) k) (lowerPoint i (T.point ord x)) (Real.exp (-(K*(1+T.re i x)))) (Gevrey.geom C k))
    (N : ℕ) (hv : ∀ᶠ x in T.points 0 (T.active i e),ContDiffAt ℝ N V (lowerPoint i (T.point ord x)) ∧
      ∀ k,1 ≤ k → k ≤ N → ‖iteratedFDeriv ℝ k V (lowerPoint i (T.point ord x))‖ ≤ Real.exp (D*(1+T.re i x))) :
    ∃ r > 0,∃ E,∀ᶠ x in T.points 0 (T.active i e),L.FrozenAt bg i F (.shifted j δ a tag V W) N r E (T.point ord x) := by
  obtain ⟨b,hb,hh⟩ := Gevrey.freeze_geom N
  let M := max D ((N:ℝ)*(N+1+K))
  have hM : 0 ≤ M := le_trans (by positivity) (le_max_right _ _)
  let E := |b| + (N+1)*M + |C|
  refine ⟨δ/32,by positivity,E,?_⟩
  have h1 := (T.compensation ord i 0 hδ 8).filter_mono (T.active_zone i e 0)
  have h2 := (T.compensation ord i 0 (show 0 < δ/32 by positivity) E).filter_mono (T.active_zone i e 0)
  have h3 := (T.compensation ord i 0 hδ (2*a+1)).filter_mono (T.active_zone i e 0)
  filter_upwards [h1,h2,h3,he,hw,hv,ht] with x h1 h2 h3 he hW hv ht
  let z := T.point ord x
  let y := lowerPoint i z
  let X := compensated j none z
  let u := 1+T.re i x
  have hu : 1 ≤ u := le_add_of_nonneg_right h1.nonneg
  have hu' : 0 ≤ u := zero_le_one.trans hu
  have O : Gevrey.Order 0 δ X := ⟨hδ,le_rfl,by norm_num,(le_mul_of_one_le_right (by norm_num) hu).trans
    (h1.dominates j none hj ho hl (by simp)).2⟩
  have hlow : δ*X/2 < V y := by
    have ht : (2*a+1)*u ≤ δ*X := (h3.dominates j none hj ho hl (by simp)).2
    change V y = δ*X-a at he
    linarith [le_mul_of_one_le_right (by linarith : 0 ≤ 2*a+1) hu]
  have hhigh : V y ≤ δ*X := he.le.trans (sub_le_self _ ha)
  let W' := W (tag z)
  have ha k hk := (hW k hk).hol _ (mem_closedBall_self (Real.exp_pos _).le)
  have hc k (hk : k < Gevrey.upper δ X) : ContDiffAt ℝ N (W' k) y := (ha k hk).restrictScalars.contDiffAt
  let H := Real.exp (M*u)
  have hH : 1 ≤ H := Real.one_le_exp (mul_nonneg hM hu')
  have hJ := hh O hlow hhigh hC hv.1 hH (fun k h h' => (hv.2 k h h').trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) hu'))) hc
    (fun k hk a h => ((hW k hk).exp_jet hK hu le_rfl h).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) hu'))
      ((hW k hk).nonneg (Real.exp_pos _).le)))
  have hG : b*H^(N+1)*C ≤ Real.exp (E*u) := by
    unfold E H
    rw [add_mul,add_mul _ _ u,Real.exp_add,Real.exp_add,mul_assoc ((N:ℝ)+1),← Nat.cast_add_one,Real.exp_nat_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (Gevrey.constant_exp b hu) (by positivity))
      (Gevrey.constant_exp C hu) hC (by positivity)
  let S := RowFormula.shifted j δ a tag V W
  have hlive : S.live =ᶠ[𝓝 y] Gevrey.realize V W' :=
    ht.mono fun w hw => congrArg (fun e => Gevrey.realize V (W e) w) hw
  have hfr : S.frozen z = Gevrey.freeze (V y) W' := by rw [he]; rfl
  have hright := hhigh.trans_lt O.right
  change L.FrozenAt bg i F S N _ _ z
  refine ⟨.of_forall fun _ w hb hw => (hr w hb).trans (congrArg S.live hw),
    (Gevrey.smooth hv.1 hright hc).congr_of_eventuallyEq hlive,?_,?_,?_,?_⟩
  · rw [hfr]; exact Gevrey.freeze_hol hright.le ha
  · rw [hfr]; exact hlive.eq_of_nhds
  · exact (Gevrey.jetSum_congr hlive N).le.trans (hJ.1.trans hG)
  change L.JetDamped i z _ (Gevrey.jetSum N (S.live - S.frozen z) y)
  rw [hfr,Gevrey.jetSum_congr (hlive.sub .rfl)]
  refine .cutoff j none hj ho hl (by simp) (hJ.2.trans ((mul_le_mul_of_nonneg_right hG (Real.exp_pos _).le).trans ?_))
  rw [← Real.exp_add,Real.exp_le_exp]
  have hh : E*u ≤ δ/32*X := (h2.dominates j none hj ho hl (by simp)).2
  change E*u + -(δ/16)*X ≤ -(δ/32)*X
  linarith

end Hilbert16.Flags.Layout
