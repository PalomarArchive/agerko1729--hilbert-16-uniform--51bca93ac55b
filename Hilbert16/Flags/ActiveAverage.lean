module

public import Hilbert16.Flags.DevelopPull

@[expose] public section

/-! Uniform smoothness, growth and antiholomorphic derivative
estimates for compact averages on an active band. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer CompactJet
variable {α : Type*} {β X Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p δ : ℝ} (T : L.Moving m A B U p) {i : Fin (n+1)}
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def JointWithin (ord : β × ℂ → Y) (i : Fin (n+1)) (δ : ℝ) (V : Point n Y → ℂ) :=
  ∀ᶠ x in T.points 0 (T.active i δ), ContDiffAt ℝ 1 (T.loose V x.1) (x.2,ord x)

variable [NormedAddCommGroup X] [NormedSpace ℝ X] {S : Set X} [CompactSpace S]
  (M : C(S,ℂ) →L[ℂ] ℂ) {ord : β × ℂ → Y} {V : Point n (Y × X) → ℂ}

omit [CompactSpace S] in
lemma active_joint_wide (hv : (T.wide S).JointWithin (pairOrd ord) i δ V) :
    ∀ᶠ x in T.points 0 (T.active i δ), ∀ t ∈ S, ContDiffAt ℝ 1 (T.loose V x.1) (x.2,ord x,t) :=
  (T.every_wide S (O := T.active i δ)).mp hv

lemma active_joint_mean (hv : (T.wide S).JointWithin (pairOrd ord) i δ V) :
    T.JointWithin ord i δ (Tree.meanRow M V) := by
  filter_upwards [T.active_joint_wide hv] with x hx
  let f : (ℂ × Y) × X → ℂ := fun w => T.loose V x.1 (w.1.1,w.1.2,w.2)
  have hf (t) (ht : t ∈ S) : ContDiffAt ℝ 1 f ((x.2,ord x),t) :=
    ContDiffAt.comp (f := fun w : (ℂ × Y) × X => (w.1.1,w.1.2,w.2)) ((x.2,ord x),t) (hx t ht)
      (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))
  exact smooth_mean M hf

omit [CompactSpace S] in
lemma active_packaged_joint (hv : (T.wide S).JointWithin (pairOrd ord) i δ V) :
    ∀ᶠ x in T.points 0 (T.active i δ), ∀ t : S,
      T.packaged S ord V x t = (T.wide S).eval (pairOrd ord) V (pack x t.val) := by
  filter_upwards [T.active_joint_wide hv] with x hx t
  exact ODE.substitute_apply (fun u : S =>
    (hx _ u.property).continuousAt.comp_of_eq (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)) rfl) t

lemma active_mean_growth (hv : (T.wide S).JointWithin (pairOrd ord) i δ V)
    (hg : (T.wide S).Growth i 0 ((T.wide S).active i δ) ((T.wide S).eval (pairOrd ord) V)) :
    T.Growth i 0 (T.active i δ) (T.eval ord (Tree.meanRow M V)) := by
  obtain ⟨H,hH,K,hK,he⟩ := hg
  refine ⟨H,hH,K+‖M‖,add_nonneg hK (norm_nonneg _),?_⟩
  filter_upwards [T.active_packaged_joint hv,(T.every_wide S (O := T.active i δ)).mp he] with x hx he
  rw [eval_mean,show H*(T.Z i x).re+(K+‖M‖)=‖M‖+(H*(T.Z i x).re+K) by ring,Real.exp_add]
  exact mean_norm M (Real.exp_pos _).le fun t => by rw [hx]; exact he _ t.property

lemma active_mean_pole_growth [Nonempty S] (hv : (T.wide S).JointWithin (pairOrd ord) i δ V)
    (hg : (T.wide S).PoleGrowth i 0 ((T.wide S).active i δ) ((T.wide S).eval (pairOrd ord) V)) :
    T.PoleGrowth i 0 (T.active i δ) (T.eval ord (Tree.meanRow M V)) := by
  obtain ⟨N,H,hH,K,hK,he⟩ := hg
  refine ⟨N,H,hH,K+‖M‖,add_nonneg hK (norm_nonneg _),?_⟩
  filter_upwards [T.active_packaged_joint hv,(T.every_wide S (O := T.active i δ)).mp he] with x hx he
  rw [eval_mean,show H*T.re i x+(K+‖M‖)=‖M‖+(H*T.re i x+K) by ring,Real.exp_add]
  obtain ⟨t,ht⟩ := max_norm M (T.packaged S ord V x)
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
  rw [mul_left_comm,hx]
  exact mul_le_mul_of_nonneg_left (he t.val t.property) (Real.exp_pos _).le

variable [NormedSpace ℂ Y] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] [m.NeBot] {K : Set Y}

omit [CompactSpace S] in
lemma active_joint_path (ho : T.OnBand ord K 0) (hv : (T.wide S).JointWithin (pairOrd ord) i δ V) :
    ∀ᶠ x in T.points 0 (T.active i δ), ∀ t ∈ S, ContDiffAt ℝ 1
      (fun u : ℂ × X => T.loose V x.1 (u.1,ord (x.1,u.1),u.2)) (x.2,t) := by
  filter_upwards [T.active_joint_wide hv,(ho.higher (Fin.zero_le i)).hol.filter_mono (T.active_zone _ _ _)] with x hx ho t ht
  have hu : ContDiffAt ℝ 1 (fun u : ℂ × X => ord (x.1,u.1)) (x.2,t) :=
    ContDiffAt.comp (f := Prod.fst) (x.2,t) ho.restrictScalars.contDiffAt contDiffAt_fst
  exact ContDiffAt.comp (f := fun u : ℂ × X => (u.1,ord (x.1,u.1),u.2)) _ (hx t ht)
    (contDiffAt_fst.prodMk (hu.prodMk contDiffAt_snd))

variable [Nonempty S]

theorem active_mean_regular (ho : T.OnBand ord K 0) (hv : (T.wide S).JointWithin (pairOrd ord) i δ V)
    (hg : (T.wide S).ActiveRow i δ ((T.wide S).eval (pairOrd ord) V)) :
    T.ActiveRow i δ (T.eval ord (Tree.meanRow M V)) := by
  have hh := T.active_joint_path ho hv
  refine ⟨⟨hh.mono (fun x hx => smooth_mean M hx),T.active_mean_pole_growth M hv hg.pole.growth,?_⟩,
    fun hi => T.active_mean_growth M hv (hg.outer hi)⟩
  obtain ⟨ε,he,r,hr,hc⟩ := hg.pole.costs
  refine ⟨ε,he,r/2,half_pos hr,?_⟩
  filter_upwards [hh,(T.every_wide S (O := T.active i δ)).mp hc,
    T.cost i 0 (T.active i δ) he (half_pos hr) (norm_nonneg M),
    (T.val_large i 0 (T.active i δ)).eventually_ge_atTop 0] with x hx hc hw hn
  obtain ⟨v,hd,hv⟩ := dbar_mean M hx
  change delta (T.eval ord (Tree.meanRow M V)) x = M v at hd
  rw [hd]
  obtain ⟨t,ht⟩ := max_norm M v
  have hs := hc _ t.property
  change T.LocalCost i ε r x (CauchyGreen.dbar (fun w => T.loose V x.1 (w,ord (x.1,w),t.val)) x.2) at hs
  rw [← hv t] at hs
  rcases hs with hz | ⟨W,hW,hb⟩
  · rw [hz,norm_zero,mul_zero] at ht
    exact .inl (norm_le_zero_iff.mp ht)
  obtain ⟨_,hj,_,hk⟩ := hw W hW
  refine .inr ⟨W,hW,ht.trans ((mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans ?_)⟩
  rw [← Real.exp_add,Real.exp_le_exp]
  linarith [mul_nonneg (norm_nonneg M) (add_nonneg hj hn)]

end Hilbert16.Flags.Layout.Moving


