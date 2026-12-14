module

public import Hilbert16.Flags.AverageRows

@[expose] public section

/-! Integration of each finite cutoff preserves all transition estimates. -/

noncomputable section
open Set Filter Topology
namespace Hilbert16.Flags.Layout.Moving
open Transfer CompactJet
variable {α : Type*} {β X Y : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
  {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p) {i : Fin (n+1)}
  [NormedAddCommGroup X] {S : Set X} [CompactSpace S]
  (M : C(S,ℂ) →L[ℂ] ℂ) {ord : β × ℂ → Y} {V : Point n (Y × X) → ℂ}
  {H : ℝ → Tree n (Y × X) q} {I : Finset ℝ} {x : β × ℂ}

omit [CompactSpace S] in
lemma averaged_cutoff
    (hv : ∀ t : S, T.packaged S ord V x t = (T.wide S).eval (pairOrd ord) V (pack x t.val))
    (hh : ∀ j ∈ I, ∀ t : S, T.packaged S ord (H j).root x t =
      (T.wide S).eval (pairOrd ord) (H j).root (pack x t.val)) :
    ∃ v : C(S,ℂ), T.eval ord (Tree.meanRow M V) x -
      T.partialSum ord i I (fun j => Tree.average M (H j)) x = M v ∧
      ∀ t : S, v t = ((T.wide S).eval (pairOrd ord) V -
        (T.wide S).partialSum (pairOrd ord) i I H) (pack x t.val) := by
  refine ⟨T.packaged S ord V x - ∑ j ∈ I, Expansion.weight (T.Z i) (-j) x •
    T.packaged S ord (H j).root x,?_,?_⟩
  · simp only [partialSum,Finset.sum_apply,Pi.mul_apply,Tree.average_root,eval_mean,map_sub,map_sum,map_smul,smul_eq_mul]
  intro t
  simp only [ContinuousMap.sub_apply,ContinuousMap.sum_apply,ContinuousMap.smul_apply,smul_eq_mul,hv,Pi.sub_apply,
    partialSum,Finset.sum_apply,Pi.mul_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [hh j hj]
  rfl

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedSpace ℝ X]
  [NormedSpace ℂ Y] [NormedSpace ℂ X] [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] [m.NeBot] [Nonempty S]
  {K : Set Y} {D : Tree n (Y × X) q} {h : q ≤ n+1}

theorem fits_average (hl : D.Legal (K ×ˢ S)) (ho : T.OnBand ord K 0)
    (hv : (T.wide S).JointRows (pairOrd ord) D h) (hg : (T.wide S).Fits (pairOrd ord) D h) :
    T.Fits ord (D.average M) h := by
  induction D with
  | pair => trivial
  | step V I H ih =>
    refine ⟨T.mean_regular M ho hv.1 hg.1,fun t => ih t (hl.2 t) (hv.2 t) (hg.2.1 t),?_⟩
    intro d ε he
    let i := top h
    obtain ⟨C,hC⟩ := hg.2.2 d ε he
    have hk := T.collar_annulus i 0 he
    have hr := (T.packaged_joint hv.1).filter_mono hk
    have ht := (eventually_all_finset (I.cut d)).mpr fun j _ =>
      T.packaged_rows (hl.2 j) ho (i := i) rfl he (hv.2 j)
    refine ⟨‖M‖+C,?_⟩
    filter_upwards [hr,ht,(T.every_wide S (O := T.collar i ε)).mp hC] with x hr ht hC
    obtain ⟨v,hv,ht⟩ := T.averaged_cutoff M (i := i) (V := V) hr ht
    change ‖T.eval ord (Tree.meanRow M V) x-T.partialSum ord i (I.cut d) (fun j => Tree.average M (H j)) x‖ ≤ _
    rw [hv,add_sub_assoc,Real.exp_add]
    exact mean_norm M (Real.exp_pos _).le fun t => by rw [ht]; exact hC _ t.property

omit [IsScalarTower ℝ ℂ Y] [CompleteSpace Y] [m.NeBot] [Nonempty S] in
theorem concentrates_average (hl : D.Legal (K ×ˢ S))
    (hv : (T.wide S).JointRows (pairOrd ord) D h)
    (hc : (T.wide S).Concentrates (pairOrd ord) (K ×ˢ S) D h) :
    T.Concentrates ord K (D.average M) h := by
  induction q with
  | zero => trivial
  | succ q ih =>
    refine ⟨?_,?_⟩
    · intro u hu y hy ho
      rw [Tree.average_root,Tree.average_center]
      have ha : ∀ t ∈ S, ContinuousAt D.centerValue (y,t) := by
        rw [Tree.center_array]
        exact fun t ht => (hl.analytic_array _ _ ⟨hy,ht⟩).continuousAt
      have ht : Tendsto (T.packaged S ord D.root) u (𝓝 (bundle S D.centerValue y)) := by
        refine Metric.tendsto_nhds.mpr fun ε he => ?_
        have hj := T.wide_limit S (isCompact_iff_compactSpace.mpr inferInstance) ha hu ho
          (fun hk t ht hv => hc.1 hk (y,t) ⟨hy,ht⟩ hv) (half_pos he)
        filter_upwards [(T.packaged_joint hv.1).filter_mono hu,hj] with x hx hj
        rw [dist_eq_norm]
        refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos he).le).mpr fun t => ?_) (half_lt_self he)
        rw [ContinuousMap.sub_apply,hx,CompactJet.apply S ha]
        exact hj _ t.property
      exact M.continuous.continuousAt.tendsto.comp ht
    cases D
    exact ih (hl.2 0) (hv.2 0) hc.2

end Hilbert16.Flags.Layout.Moving
