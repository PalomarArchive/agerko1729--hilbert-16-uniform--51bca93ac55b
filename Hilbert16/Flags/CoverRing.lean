module

public import Hilbert16.Flags.RateCover

@[expose] public section

/-! Scalar presentations stable under refinements of the ordered
chart. This definition is intrinsic to the independent chart. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Chart
open Flags Complexify Insertion Box.GermRing
variable (C : Chart)

def Universal (f : C.Scalar) : Prop :=
  ∀ {α : Type} {D : System α} {B : Box} {G : StateGraph D B} {bg}, G.Linked bg →
    ∀ {g}, C.Cover G.chart g → f ∘ g ∈ (G.presented bg).ring

def universal : C.box.GermRing where
  ring :=
    { carrier := C.Universal
      zero_mem' := by intro α D B G bg h g p; exact (G.presented bg).ring.zero_mem
      one_mem' := by intro α D B G bg h g p; exact (G.presented bg).ring.one_mem
      add_mem' := by intro f k hf hk α D B G bg h g p; exact (G.presented bg).ring.add_mem (hf h p) (hk h p)
      neg_mem' := by intro f hf α D B G bg h g p; exact (G.presented bg).ring.neg_mem (hf h p)
      mul_mem' := by intro f k hf hk α D B G bg h g p; exact (G.presented bg).ring.mul_mem (hf h p) (hk h p) }
  constants := by intro c α D B G bg h g p; exact (G.presented bg).constants c
  germ := by intro f k hf he α D B G bg h g p; exact (G.presented bg).germ (hf h p) (he.comp_tendsto p.ambient)

lemma universal_operations : C.universal.Operates := by
  intro I _ F b s hf ht hs α D B G bg h g P
  exact h.probe.operates (F := F ∘ g) (fun i => hf i h P) (ht.comp P.ambient) hs

variable {C} {E : Chart} {g : E.box.X × E.box.Y → C.box.X × C.box.Y} (P : C.Cover E g) {f : C.Scalar}

include P in
lemma Cover.ring (h : f ∈ C.universal.ring) : f ∘ g ∈ E.universal.ring := by
  intro α D B G bg hg k Q
  exact h hg (P.comp Q)

lemma Cover.linear {a : E.box.X × E.box.Y →L[ℝ] C.box.X × C.box.Y} (P : C.Cover E a)
    (hf : f ∈ C.universal.full) : f ∘ a ∈ E.universal.full := by
  intro k
  induction k generalizing f with
  | zero => exact ⟨P.ring (mem hf),(P.ambient.eventually (Box.GermRing.analytic hf)).mono (fun _ hx => hx.comp (a.analyticAt _))⟩
  | succ k ih =>
    refine ⟨ih hf,fun v => (ih (partials hf (a v))).congr ?_⟩
    filter_upwards [P.ambient.eventually (Box.GermRing.analytic hf)] with x hx
    exact (DFunLike.congr_fun (hx.differentiableAt.hasFDerivAt.comp x a.hasFDerivAt).fderiv v).symm

include P in
theorem Cover.regular_pull : C.W.Pull E.W g := by
  refine ⟨P.ambient,?_,fun i => ?_⟩
  · let p := project C.box.Y Complex.reCLM
    have ht := (p.analyticAt _).comp ((P.analytic.restrictScalars (𝕜 := ℝ)).comp ((incline E.box.Y).analyticAt _))
    refine (E.W.read_ordinary ht).congr ?_
    filter_upwards [P.real] with w hw
    exact (congrArg p hw).trans (project_re _ _)
  have he := P.scale i.rev
  rw [Fin.rev_rev] at he
  obtain ⟨a,ha⟩ := Scales.forms_le_corrected (E.W.scale_mem (P.index i.rev).rev)
  exact ⟨a,ha.congr (he.symm.add .rfl)⟩

theorem universal_regular (hd : C.W.Differential) (hf : C.W.Regular f) : f ∈ C.universal.full := by
  refine closed (P := C.W.Regular) ?_ (fun _ h => (h.derivatives hd).analytic)
    (fun _ h => (h.derivatives hd).regular) hf
  intro f hf α D B G bg h g P
  exact h.probe.regular_signed (P.regular_pull.regular hd.analytic G.scales_analytic hf)

theorem universal_sub (σ : ℕ → ℕ) (hs : StrictMono σ) : (C.sub σ hs).universal.full = C.universal.full := by
  let a := ContinuousLinearMap.id ℝ (C.box.X × C.box.Y)
  have h : C.Cover (C.sub σ hs) a := ⟨tendsto_id,tendsto_id,id,fun _ h => h,fun _ => .rfl,id,analyticAt_id,rfl,.of_forall fun _ => rfl⟩
  have k : (C.sub σ hs).Cover C a := ⟨tendsto_id,tendsto_id,id,fun _ h => h,fun _ => .rfl,id,analyticAt_id,rfl,.of_forall fun _ => rfl⟩
  exact le_antisymm (fun _ hf => k.linear hf) (fun _ hf => h.linear hf)

end Hilbert16.Elimination.Chart

namespace Hilbert16.Insertion.StateGraph
open Flags Layout Complexify Elimination Box.GermRing
variable {α : Type} {D : System α} {B : Box} {G : StateGraph D B}
  {bg : Fin (D.n+1) → ComplexSpace B.Y → ℂ} (h : G.Linked bg) {f : B.Scalar}
include h

theorem Linked.universal_le : G.chart.universal.full ≤ (G.presented bg).full := by
  intro f hf
  refine closed (P := fun f => f ∈ G.chart.universal.full) ?_ (fun _ h => Box.GermRing.analytic h)
    (fun _ h => partials h) hf
  intro f hf
  exact (mem hf) h (Chart.Cover.refl _)

theorem Linked.universal_inv (hf : f ∈ G.chart.universal.full) (hs : B.Stable f) : f⁻¹ ∈ G.chart.universal.full := by
  obtain ⟨c,hc,ht⟩ := hs
  have hb := Box.bounded_slice (G := f) (ht.abs.eventually (eventually_le_nhds (lt_add_one _)))
  obtain ⟨a,ha⟩ := h.probe.bounded_limit (mem (h.universal_le hf)) hb
  have : B.slices.NeBot := by unfold Box.slices; infer_instance
  have he := tendsto_nhds_unique ht ((ha.mono_left B.ranges_le_nearby).comp (B.slice_limit B.b))
  exact inverse G.chart.universal_operations hf ha (he ▸ hc)

theorem Linked.universal_normalize (hf : f ∈ G.chart.universal.full) (e : Exponent (D.n+1)) :
    G.W.normalize e f ∈ G.chart.universal.full := by
  have hh := Chart.universal_regular (C := G.chart) h.differential (G.W.regular_monomial (-e))
  refine Box.GermRing.congr (G.chart.universal.full.mul_mem hf hh) (.of_forall fun w => ?_)
  change f w * G.W.monomial (-e) w = f w / G.W.monomial e w
  rw [eq_div_iff (G.W.pos _ _).ne',mul_assoc,← Pi.mul_apply,← Scales.add,neg_add_cancel,Scales.one,Pi.one_apply,mul_one]

end Hilbert16.Insertion.StateGraph


