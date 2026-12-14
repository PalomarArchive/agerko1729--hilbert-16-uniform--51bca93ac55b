module

public import Hilbert16.Flags.SliceOperation

@[expose] public section

/-! Canonical complex ordinary coordinates and entire affine backgrounds. -/

noncomputable section
open Function Filter Set Topology
open scoped Classical
namespace Hilbert16.Elimination.Flagged
open Flags Layout Transfer
variable {ι : Type} [Fintype ι] {x : ℕ → ι → ℝ} (C : Flagged x)

abbrev ComplexOrdinary := ↥C.frame.ordinary → ℂ

lemma background_extension (i : Fin (C.n+1)) :
    ∃ b : C.ComplexOrdinary → ℂ, (∀ z, AnalyticAt ℂ b z) ∧
      ∀ w : ℕ × C.box.Y, C.layout.dep i → b (Complexify.lift w.2) = C.bg i w := by
  by_cases hi : C.layout.dep i
  swap
  · exact ⟨fun _ => 0,fun _ => analyticAt_const,fun _ h => (hi h).elim⟩
  obtain ⟨A,c,h⟩ := C.affine (C.layout.eqn _ hi).affine
  let B := fun z : C.ComplexOrdinary => (∑ j, z j * (A (Pi.single j 1):ℂ)) + c
  refine ⟨B,fun z => (Finset.analyticAt_fun_sum _ (fun j _ =>
    ((ContinuousLinearMap.proj j : C.ComplexOrdinary →L[ℂ] ℂ).analyticAt z).mul analyticAt_const)).add
      analyticAt_const,fun w _ => ?_⟩
  have hb : C.bg i w = A w.2 + c := by
    unfold bg
    rw [Layout.background,dite_eq_left hi]
    exact h _
  have he : A w.2 = ∑ j, w.2 j * A (Pi.single j 1) := by
    nth_rw 1 [← Complexify.sum_basis w.2]
    rw [map_sum]
    simp only [map_smul,smul_eq_mul]
    congr!
  simp [B,hb,he,Complexify.lift]

def standardSlice : C.SliceMap C.ComplexOrdinary where
  lift := Complexify.lift
  analytic := Eventually.of_forall Complexify.analytic_lift
  bg i := (C.background_extension i).choose
  background := Eventually.of_forall fun y k i hi => (C.background_extension i).choose_spec.2 (k,y) hi

theorem standardSlice_holo (i : Fin (C.n+1)) (z : C.ComplexOrdinary) :
    AnalyticAt ℂ (C.standardSlice.bg i) z := (C.background_extension i).choose_spec.1 z

namespace SliceMap
variable {C} {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedSpace ℝ Y]
  (S : C.SliceMap Y)

def Ready (g : C.box.Scalar) (c : ℝ) : Prop :=
  ∃ D, S.Input D g ∧ (D.centerValue (S.lift C.box.b)).re = c

variable {S} {g f : C.box.Scalar} {c : ℝ}

theorem Ready.congr (h : S.Ready g c) (he : g =ᶠ[C.box.nearby] f) : S.Ready f c := by
  obtain ⟨D,hd,hv⟩ := h
  exact ⟨D,hd.congr he,hv⟩

theorem Ready.limit (h : S.Ready g c) : Tendsto g C.box.nearby (𝓝 c) := by
  obtain ⟨D,hd,rfl⟩ := h
  exact hd.real_limit.2

theorem Ready.mem (h : S.Ready g c) : (g : Germ C.box.nearby ℝ) ∈ S.functions := by
  obtain ⟨D,hd,_⟩ := h
  exact ⟨_,_,hd.toRepresents,rfl⟩

theorem Ready.analytic {I : Type} [Fintype I] {g : I → C.box.Scalar} {c : I → ℝ}
    (hg : ∀ i, S.Ready (g i) (c i)) {f : (I → ℝ) → ℝ} (hf : AnalyticAt ℝ f c) :
    S.Ready (fun w => f (fun i => g i w)) (f c) := by
  have ht' : Tendsto (fun w i => g i w) C.box.nearby (𝓝 c) := tendsto_pi_nhds.mpr fun i => (hg i).limit
  choose D hd hv using hg
  have he : S.target D = c := funext hv
  obtain ⟨T,ht⟩ := Input.analytic hd (he.symm ▸ hf)
  have : C.box.nearby.NeBot := (C.box.hits.mono_right C.box.ranges_le_nearby).neBot
  exact ⟨T,ht,tendsto_nhds_unique ht.real_limit.2 (hf.continuousAt.tendsto.comp ht')⟩

theorem ready_monomial (S : C.SliceMap Y) {e : Exponent (C.n+1)} (he : 0 < e) :
    S.Ready (C.weights.monomial e) 0 := by
  have h := S.input_atom he.le (a := fun _ => 1) (b := fun _ => 1) analyticAt_const
    (Eventually.of_forall fun _ => rfl)
  refine ⟨_,h.congr (Eventually.of_forall fun w => mul_one _),?_⟩
  simp [Tree.center_atom,he.ne]

theorem monomial_mem (S : C.SliceMap Y) (e : Exponent (C.n+1)) :
    (C.weights.monomial e : Germ C.box.nearby ℝ) ∈ S.functions :=
  ⟨_,_,S.scalar e 1,Germ.coe_eq.mpr (Eventually.of_forall fun _ => mul_one _)⟩

end SliceMap

theorem ready_ordinary {f : C.box.Y → ℝ} (hf : AnalyticAt ℝ f C.box.b) :
    C.standardSlice.Ready (f ∘ Prod.snd) (f C.box.b) := by
  obtain ⟨F,hF,he⟩ := Complexify.exists_local hf
  have h := C.standardSlice.input_atom (e := 0) le_rfl hF he
  rw [C.weights.one,one_mul] at h
  refine ⟨_,h,?_⟩
  rw [Tree.center_atom,ite_eq_left rfl]
  exact congrArg Complex.re he.self_of_nhds

end Hilbert16.Elimination.Flagged
