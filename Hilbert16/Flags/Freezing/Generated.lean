module

public import Hilbert16.Flags.Freezing.Atom

@[expose] public section

/-! Positive generators on balls about the active coordinates.
The same buffers work in all subtrees. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι Y : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n N q : ℕ}
  {L : Layout f l n} {i : Fin (n+1)} {z : Point n Y} {r C t K M A B U p e : ℝ}
variable [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {bg : Fin (n+1) → Y → ℂ} {J : Set Y} {F : Point n Y → ℂ} {S : RowFormula n Y}

open Generated
variable [IsScalarTower ℝ ℂ Y] {P I : Type} [Fintype P] [Fintype I] {H : P → Space Y I ℂ → ℂ}

omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma Moving.Inputs.halo_character [m.NeBot] {T : L.Moving m A B U p} {ord : β × ℂ → Y} {K : Set Y}
    (ho : T.Inputs bg J K ord) (h : q+1 ≤ n+1) (hA : 0 < A) {a : Exponent (q+1)}
    (ha : 0 < a) (hb : Buffers A (extend h a)) (e : ℝ) :
    Tendsto (fun v => character (rawStack h) (.ofAdd a) v.2) (T.halo ord (top h) e) (𝓝 0) := by
  let i := top h
  let χ := character (rawStack (Y := Y) h) (.ofAdd a)
  let Q := affineValue (Y := Y) (extend h a) (fun _ => 0)
  have hd := (ho.affine_change i e (g := fun _ => 0) (fun _ hx => extend_le h a hx) analyticOnNhd_const).gap
    (T.halo_large ord i e)
  have ht := (T.character_small h hA ha hb 0).comp (T.halo_zone ord i e)
  have hq : Tendsto (fun v => Complex.exp (-(Q v.2-Q (T.point ord v.1)))) (T.halo ord i e) (𝓝 1) := by
    simpa only [neg_zero,Complex.exp_zero] using hd.neg.cexp
  have hs : Tendsto (fun v => χ (T.point ord v.1)) (T.halo ord i e) (𝓝 0) := ht
  have hh := hq.mul hs
  rw [mul_zero] at hh
  refine hh.congr' (.of_forall fun v => ?_)
  change _*Complex.exp (-charge (rawStack h) a (T.point ord v.1)) = Complex.exp (-charge (rawStack h) a v.2)
  rw [raw_charge,raw_charge,← Complex.exp_add]
  congr 1
  simp only [Q];ring

omit [NormedSpace ℝ Y] [IsScalarTower ℝ ℂ Y] in
lemma raw_analytic (h : q+1 ≤ n+1) (a : Exponent (q+1)) (z : Point n Y) :
    AnalyticAt ℂ (character (rawStack h) (.ofAdd a)) z := by
  rw [raw_weight]
  exact (analyticAt_const.mul (affine_analytic analyticAt_const)).cexp

omit [Fintype P] in
lemma FreezingOn.generated_fn (hM : 0 < M) (h : q+1 ≤ n+1) (a : Generators (q+1) P I)
    (hb : ∀ A ≥ M,∀ j,Buffers A (extend h (a.step j))) {F : Space Y I ℂ → ℂ}
    (ha : ∀ y ∈ J, AnalyticAt ℂ F (y,0)) :
    L.FreezingOn M bg J (top h) (fun w => F (w.2,a.inputs (Generated.character (rawStack h)) w)) := by
  let i := top h
  let R := a.inputs (Generated.character (rawStack (Y := Y) h))
  let G := fun w => F (w.2,R w)
  refine FreezingOn.of_halo (G := G) (fun w _ => ?_) ?_
  · have he : R (lowerPoint i w) = R w := funext fun j => raw_lower h (a.step j) w
    exact congrArg (fun r => F (w.2,r)) he.symm
  intro β m _ A B U p T ord K hA ho
  refine .of_forall fun e => ?_
  have hr : Tendsto (fun v => R v.2) (T.halo ord i e) (𝓝 0) :=
    tendsto_pi_nhds.mpr fun j => ho.halo_character h (hM.trans_le hA) (a.pos j) (hb A hA j) e
  have hF : ContinuousOn (fun y => F (y,0)) K := fun y hy =>
    ((ha y (ho.subset hy)).comp_of_eq (analyticAt_id.prod analyticAt_const) rfl).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := ho.band.compact.exists_bound_of_continuousOn hF
  refine ⟨|C+1|,ho.band.halo_compact i e fun u hu y hy _ hY => ?_⟩
  have hW := hY.prodMk_nhds (hr.mono_left hu)
  have hV := ha y (ho.subset hy)
  have hS := (hV.continuousAt.norm.tendsto.comp hW).eventually
    (eventually_le_nhds ((hC y hy).trans_lt (lt_add_one C)))
  filter_upwards [hW.eventually hV.eventually_analyticAt,hS,((T.halo_large ord i e).mono_left hu).eventually_ge_atTop 0]
    with v hv hz hw
  have ht : AnalyticAt ℂ R v.2 := AnalyticAt.pi fun j => raw_analytic h (a.step j) _
  exact ⟨hv.comp_of_eq (analyticAt_snd.prod ht) rfl,hz.trans (jet_const_cost (le_add_of_nonneg_right hw) _)⟩

theorem FreezingOnTree.generated (hM : 0 < M) (h : q ≤ n+1) (a : Generators q P I)
    (hb : ∀ A ≥ M,∀ j,Buffers A (extend h (a.step j)))
    (ha : ∀ y ∈ J, ∀ p, AnalyticAt ℂ (H p) (y,0)) :
    L.FreezingOnTree M bg J (Tree.generated h a H) h := by
  induction q generalizing P I with
  | zero => trivial
  | succ q ih =>
    constructor
    · let χ := character (rawStack (Y := Y) h)
      let C := fun p => χ (.ofAdd (a.shift p)) * (fun w => H p (w.2,a.inputs χ w))
      have he : (Tree.generated h a H).root = ∑ p,C p := by
        funext w
        rw [generated_root,Finset.sum_apply]
        rfl
      rw [he]
      exact FreezingOn.univ_sum fun p => (FreezingOn.character hM h (a.shift p)).mul
        (FreezingOn.generated_fn hM h a hb (fun y hy => ha y hy p))
    intro t
    rw [Tree.generated,Tree.next]
    split
    · refine ih _ _ ?_ (fun _ hy => a.fn_analytic (ha _ hy) t)
      intro A hA j
      change Buffers A (extend _ (Exponent.tail (a.step j.val)))
      rw [extend_tail h j.2]
      exact hb A hA j.val
    exact zero _

end Hilbert16.Flags.Layout
