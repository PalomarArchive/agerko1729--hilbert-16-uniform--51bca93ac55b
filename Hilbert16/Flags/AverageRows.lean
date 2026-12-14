module

public import Hilbert16.Flags.TreeAverage

@[expose] public section

/-! Outer growth and allowed costs of a compact average. -/

noncomputable section
open Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer CompactJet
variable {α : Type*} {β X Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p) {i : Fin (n+1)}
  [NormedAddCommGroup X] {S : Set X} [CompactSpace S]
  (M : C(S,ℂ) →L[ℂ] ℂ) {ord : β × ℂ → Y} {V : Point n (Y × X) → ℂ}

def packaged (S : Set X) (ord : β × ℂ → Y) (V : Point n (Y × X) → ℂ) (x : β × ℂ) :=
  pool S fun t => T.loose V x.1 (x.2,ord x,t)

omit [CompactSpace S] in
lemma eval_mean (x) : T.eval ord (Tree.meanRow M V) x = M (T.packaged S ord V x) := rfl

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℝ X]

omit [CompactSpace S] in
lemma packaged_joint (hv : (T.wide S).JointRow (pairOrd ord) i V) :
    ∀ᶠ x in T.points 0 (T.annulus i), ∀ t : S,
      T.packaged S ord V x t = (T.wide S).eval (pairOrd ord) V (pack x t.val) := by
  filter_upwards [T.joint_wide hv] with x hx t
  exact ODE.substitute_apply (fun u : S =>
    (hx _ u.property).continuousAt.comp_of_eq (continuousAt_const.prodMk (continuousAt_const.prodMk continuousAt_id)) rfl) t

variable [NormedSpace ℂ Y] [NormedSpace ℂ X] [m.NeBot] {K J : Set Y}

omit [CompactSpace S] in
lemma packaged_rows {D : Tree n (Y × X) q} {h : q ≤ n+1}
    (hl : D.Legal (K ×ˢ S)) (ho : T.OnBand ord K 0) (hi : q = i.val) {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) 1)
    (hv : (T.wide S).JointRows (pairOrd ord) D h) :
    ∀ᶠ x in T.points 0 (T.collar i ε), ∀ t : S,
      T.packaged S ord D.root x t = (T.wide S).eval (pairOrd ord) D.root (pack x t.val) := by
  cases D with
  | pair f =>
    filter_upwards [(ho.higher (Fin.zero_le i)).mem.filter_mono (T.collar_zone i 0 he)] with x hx t
    exact CompactJet.apply S (fun u hu => (hl (Tree.sign (T.point ord x)) (ord x,u) ⟨hx,hu⟩).continuousAt) t
  | step V I H =>
    exact (T.packaged_joint hv.1).filter_mono (T.collar_annulus_of (j := top h)
      (by change (top h).val ≤ i.val; unfold top; simp only; omega)
      (by unfold top; simp only; omega) 0 he)

omit [NormedSpace ℂ Y] [NormedSpace ℂ X] [m.NeBot] in
lemma mean_growth (hv : (T.wide S).JointRow (pairOrd ord) i V)
    (hg : (T.wide S).Growth i 0 ((T.wide S).annulus i) ((T.wide S).eval (pairOrd ord) V)) :
    T.Growth i 0 (T.annulus i) (T.eval ord (Tree.meanRow M V)) := by
  obtain ⟨H,hH,K,hK,he⟩ := hg
  refine ⟨H,hH,K+‖M‖,add_nonneg hK (norm_nonneg _),?_⟩
  filter_upwards [T.packaged_joint hv,(T.every_wide S (O := T.annulus i)).mp he] with x hx he
  rw [eval_mean,show H*(T.Z i x).re+(K+‖M‖)=‖M‖+(H*(T.Z i x).re+K) by ring,Real.exp_add]
  exact mean_norm M (Real.exp_pos _).le fun t => by rw [hx]; exact he _ t.property

omit [NormedSpace ℂ Y] [NormedSpace ℂ X] [m.NeBot] in
lemma mean_pole_growth [Nonempty S] (hv : (T.wide S).JointRow (pairOrd ord) i V)
    (hg : (T.wide S).PoleGrowth i 0 ((T.wide S).annulus i) ((T.wide S).eval (pairOrd ord) V)) :
    T.PoleGrowth i 0 (T.annulus i) (T.eval ord (Tree.meanRow M V)) := by
  obtain ⟨N,H,hH,K,hK,he⟩ := hg
  refine ⟨N,H,hH,K+‖M‖,add_nonneg hK (norm_nonneg _),?_⟩
  filter_upwards [T.packaged_joint hv,(T.every_wide S (O := T.annulus i)).mp he] with x hx he
  rw [eval_mean,show H*T.re i x+(K+‖M‖)=‖M‖+(H*T.re i x+K) by ring,Real.exp_add]
  obtain ⟨t,ht⟩ := max_norm M (T.packaged S ord V x)
  refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
  rw [mul_left_comm,hx]
  exact mul_le_mul_of_nonneg_left (he t.val t.property) (Real.exp_pos _).le

variable [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] [Nonempty S]

omit [NormedSpace ℂ X] in
theorem mean_regular (ho : T.OnBand ord K 0) (hv : (T.wide S).JointRow (pairOrd ord) i V)
    (hg : (T.wide S).RowRegular i ((T.wide S).eval (pairOrd ord) V)) :
    T.RowRegular i (T.eval ord (Tree.meanRow M V)) := by
  have hh := T.joint_path ho hv
  refine ⟨⟨hh.mono (fun x hx => smooth_mean M hx),T.mean_pole_growth M hv hg.pole.growth,?_⟩,
    fun hi => T.mean_growth M hv (hg.outer hi)⟩
  obtain ⟨ε,he,r,hr,hc⟩ := hg.pole.costs
  refine ⟨ε,he,r/2,half_pos hr,?_⟩
  filter_upwards [hh,(T.every_wide S (O := T.annulus i)).mp hc,
    T.cost i 0 (T.annulus i) he (half_pos hr) (norm_nonneg M),
    (T.val_large i 0 (T.annulus i)).eventually_ge_atTop 0] with x hx hc hw hn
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
