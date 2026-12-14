module

public import Hilbert16.Flags.SliceInput
public import Hilbert16.Flags.Complexify

@[expose] public section

/-! Real analytic substitution at the limiting ordinary inputs. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Elimination.Flagged.SliceMap
open Flags Layout Transfer
variable {ι I : Type} [Fintype ι] [Fintype I] {x : ℕ → ι → ℝ} {C : Flagged x}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  {S : C.SliceMap Y} {D : I → Tree C.n Y (C.n+1)} {g : I → C.box.Scalar}
  (h : ∀ i, S.Input (D i) (g i))

def target (S : C.SliceMap Y) (D : I → Tree C.n Y (C.n+1)) (i : I) :=
  ((D i).centerValue (S.lift C.box.b)).re

include h

omit [Fintype I] in
lemma Input.lift_target : Complexify.lift (S.target D) = Tree.tipFeed D (S.lift C.box.b) := by
  rw [Tree.center_feed]
  exact funext fun i => Complex.ext rfl (h i).real_limit.1.symm

lemma Input.common :
    ∃ J ∈ 𝓝 C.box.b, AnalyticOnNhd ℝ S.lift J ∧ (∀ i, S.Fits J (D i)) ∧
      ∀ᶠ A in atTop, ∀ i, C.layout.ConcentratesAll A S.bg (S.lift '' J) (D i) le_rfl := by
  choose U hu hf using fun i => (h i).fits
  choose V hv hc using fun i => (h i).concentrates
  let J := {y | AnalyticAt ℝ S.lift y ∧ ∀ i, y ∈ U i ∩ V i}
  have hj : J ∈ 𝓝 C.box.b := S.analytic.and (eventually_all.mpr fun i => inter_mem (hu i) (hv i))
  refine ⟨J,hj,fun _ hy => hy.1,fun i => (hf i).restrict (fun _ hy => (hy.2 i).1),?_⟩
  filter_upwards [eventually_all.mpr hc] with A hc i
  exact ConcentratesAll.restrict (hc i) (image_mono (fun _ hy => (hy.2 i).2))

lemma Input.domain {U : Set (I → ℂ)} (hu : U ∈ 𝓝 (Tree.tipFeed D (S.lift C.box.b))) :
    ∃ J ∈ 𝓝 C.box.b, AnalyticOnNhd ℝ S.lift J ∧ MapsTo (Tree.tipFeed D) (S.lift '' J) U ∧
      (∀ i, S.Fits J (D i)) ∧
      ∀ᶠ A in atTop, ∀ i, C.layout.ConcentratesAll A S.bg (S.lift '' J) (D i) le_rfl := by
  obtain ⟨J,hj,ha,hf,hc⟩ := Input.common h
  have hh := Tree.analytic_tipFeed D (fun i => (hf i).1.legal) _ (mem_image_of_mem _ (mem_of_mem_nhds hj))
  have ht := hh.continuousAt.comp S.analytic.self_of_nhds.continuousAt
  refine ⟨J ∩ (Tree.tipFeed D ∘ S.lift) ⁻¹' U,inter_mem hj (ht hu),ha.mono inter_subset_left,
    fun _ ⟨_,hy,he⟩ => he ▸ hy.2,fun i => (hf i).restrict inter_subset_left,?_⟩
  exact hc.mono fun _ hc i => ConcentratesAll.restrict (hc i) (image_mono inter_subset_left)

variable [DecidableEq I] {F : (I → ℂ) → ℂ} {f : (I → ℝ) → ℝ}

theorem Input.operation (hF : AnalyticAt ℂ F (Complexify.lift (S.target D)))
    (he : ∀ᶠ y in 𝓝 (S.target D), F (Complexify.lift y) = f y) :
    S.Input (Tree.operation D (fun i => (h i).clean) F) (fun w => f (fun i => g i w)) := by
  let hd := fun i => (h i).clean
  rw [Input.lift_target h] at hF
  obtain ⟨U,hU,ho,hm⟩ := mem_nhds_iff.mp hF.eventually_analyticAt
  have hA : AnalyticOnNhd ℂ F U := fun _ hx => hU hx
  obtain ⟨J,hj,_,ht,hf,hc⟩ := Input.domain h (ho.mem_nhds hm)
  have hl := fun i => (hf i).1
  have hk : ∀ᶠ A in atTop, C.layout.CompactAll A S.bg (S.lift '' J) U D le_rfl :=
    hc.mono (fun _ hc => ConcentratesAll.compact hc (fun i => (hl i).legal) ht ho)
  refine ⟨⟨⟨J,hj,Certified.operation hl hd ht hk hA,?_⟩,?_⟩,Tree.operation_clean _ _ _,J,hj,?_⟩
  · filter_upwards [eventually_all.mpr (fun i => (hf i).2),hk] with A hh hk
    exact HoloAll.operation hh hd hk hA
  · have hv : Tendsto (fun w i => g i w) C.box.nearby (𝓝 (S.target D)) :=
      tendsto_pi_nhds.mpr fun i => (h i).real_limit.2
    filter_upwards [eventually_all.mpr (fun i => (h i).value),hv.eventually he] with w hw he
    rw [Tree.operation_root,comp_apply,← he]
    exact congrArg F (funext hw)
  exact hc.mono fun _ hc => ConcentratesAll.operation hc hd (fun _ hy => (hA _ (ht hy)).continuousAt)

theorem Input.analytic (hf : AnalyticAt ℝ f (S.target D)) :
    ∃ T, S.Input T (fun w => f (fun i => g i w)) := by
  obtain ⟨F,hF,he⟩ := Complexify.exists_local hf
  exact ⟨_,Input.operation h hF he⟩

end Hilbert16.Elimination.Flagged.SliceMap
