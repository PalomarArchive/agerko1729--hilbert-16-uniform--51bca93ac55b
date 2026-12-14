module

public import Hilbert16.Flags.Slide

@[expose] public section

/-! Scalar presentations stable under bounded shifts on refinements of the ordered
chart. This definition is intrinsic to the independent chart. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Elimination.Chart
open Flags Complexify Insertion Box.GermRing
variable (C : Chart)

def Mobile (f : C.Scalar) : Prop :=
  ∀ {α : Type} {D : System α} {B : Box} {G : StateGraph D B} {bg}, G.Linked bg →
    ∀ {g}, C.Slide G bg g → f ∘ g ∈ (G.presented bg).ring

def mobile : C.box.GermRing where
  ring :=
    { carrier := C.Mobile
      zero_mem' := by intro α D B G bg h g p; exact (G.presented bg).ring.zero_mem
      one_mem' := by intro α D B G bg h g p; exact (G.presented bg).ring.one_mem
      add_mem' := by intro f k hf hk α D B G bg h g p; exact (G.presented bg).ring.add_mem (hf h p) (hk h p)
      neg_mem' := by intro f hf α D B G bg h g p; exact (G.presented bg).ring.neg_mem (hf h p)
      mul_mem' := by intro f k hf hk α D B G bg h g p; exact (G.presented bg).ring.mul_mem (hf h p) (hk h p) }
  constants := by intro c α D B G bg h g p; exact (G.presented bg).constants c
  germ := by intro f k hf he α D B G bg h g p; exact (G.presented bg).germ (hf h p) (he.comp_tendsto p.ambient)

lemma mobile_operations : C.mobile.Operates := by
  intro I _ F b s hf ht hs α D B G bg h g P
  exact h.probe.operates (F := F ∘ g) (fun i => hf i h P) (ht.comp P.ambient) hs

variable {C} {E : Chart} {g : E.box.X × E.box.Y → C.box.X × C.box.Y} (P : C.Cover E g) {f : C.Scalar}

include P in
lemma Cover.mobile (h : f ∈ C.mobile.ring) : f ∘ g ∈ E.mobile.ring := by
  intro α D B G bg hg k Q
  exact h hg (Q.comp hg P)

lemma Cover.mobile_linear {a : E.box.X × E.box.Y →L[ℝ] C.box.X × C.box.Y} (P : C.Cover E a)
    (hf : f ∈ C.mobile.full) : f ∘ a ∈ E.mobile.full := by
  intro k
  induction k generalizing f with
  | zero => exact ⟨P.mobile (mem hf),(P.ambient.eventually (Box.GermRing.analytic hf)).mono (fun _ hx => hx.comp (a.analyticAt _))⟩
  | succ k ih =>
    refine ⟨ih hf,fun v => (ih (partials hf (a v))).congr ?_⟩
    filter_upwards [P.ambient.eventually (Box.GermRing.analytic hf)] with x hx
    exact (DFunLike.congr_fun (hx.differentiableAt.hasFDerivAt.comp x a.hasFDerivAt).fderiv v).symm

theorem mobile_le_universal : C.mobile.full ≤ C.universal.full := by
  intro f hf
  refine closed (P := fun g => g ∈ C.mobile.full) ?_ (fun _ h => Box.GermRing.analytic h)
    (fun _ h => partials h) hf
  exact fun _ h α D B G bg hg g P => (mem h) hg (P.slide hg)

theorem mobile_power (a : Exponent C.n) : C.W.monomial a ∈ C.mobile.ring := by
  intro α D B G bg h g P
  let R := G.presented bg
  let F := fun (i : Fin C.n) w => Real.exp (-ofLex a i * C.W.Z i (g w))
  have ht (i : Fin C.n) : F i ∈ R.ring := by
    let c := -ofLex a i
    let z := G.W.Z (P.index i.rev).rev
    let f := C.W.Z i ∘ g - z
    have hf := P.offset i.rev
    have hs := P.small i.rev
    rw [Fin.rev_rev] at hf hs
    have hz := h.probe.regular_signed (G.W.regular_exp (G.W.forms.smul_mem c (G.W.scale_mem (P.index i.rev).rev)))
    let p : (_root_.Unit → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj ()
    have hu := h.probe.operates (F := fun w _ => f w) (b := fun _ => 0) (s := fun y => Real.exp (c * p y))
      (fun _ => hf) (tendsto_pi_nhds.mpr fun _ => hs) ((analyticAt_const.mul (p.analyticAt _)).rexp)
    refine R.germ (R.ring.mul_mem hu hz) (.of_forall fun w => ?_)
    change Real.exp (c * (C.W.Z i (g w) - z w)) * Real.exp (c * z w) = Real.exp (c * C.W.Z i (g w))
    rw [← Real.exp_add,← mul_add,sub_add_cancel]
  refine R.germ (R.ring.prod_mem (t := Finset.univ) (fun i _ => ht i)) (.of_forall fun w => ?_)
  simp only [Scales.monomial,Scales.charge,comp_apply,Finset.prod_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    ← Finset.sum_neg_distrib,Real.exp_sum,neg_mul,F]

theorem mobile_ordinary {s : C.box.Y → ℝ} (hs : AnalyticAt ℝ s C.box.b) : s ∘ Prod.snd ∈ C.mobile.full := by
  refine Operates.apply (R := C.mobile.complete) (Operates.complete C.mobile_operations) ?_
    (Box.tendsto_nearby tendsto_snd (.of_forall fun _ => continuousAt_snd)) hs
  intro p k
  induction k with
  | zero => exact ⟨fun {α D B G bg} _ {g} P => P.ordinary p,.of_forall fun _ => (p.analyticAt _).comp analyticAt_snd⟩
  | succ k ih =>
    have hu := Delta.affine C.mobile k (p.comp (ContinuousLinearMap.snd ℝ _ _)) 0
    exact ⟨ih,(hu.congr (.of_forall fun _ => add_zero _)).regular⟩

theorem mobile_sub (σ : ℕ → ℕ) (hs : StrictMono σ) : (C.sub σ hs).mobile.full = C.mobile.full := by
  let a := ContinuousLinearMap.id ℝ (C.box.X × C.box.Y)
  have h : C.Cover (C.sub σ hs) a := ⟨tendsto_id,tendsto_id,id,fun _ h => h,fun _ => .rfl,id,analyticAt_id,rfl,.of_forall fun _ => rfl⟩
  have k : (C.sub σ hs).Cover C a := ⟨tendsto_id,tendsto_id,id,fun _ h => h,fun _ => .rfl,id,analyticAt_id,rfl,.of_forall fun _ => rfl⟩
  exact le_antisymm (fun _ hf => k.mobile_linear hf) (fun _ hf => h.mobile_linear hf)

end Hilbert16.Elimination.Chart




