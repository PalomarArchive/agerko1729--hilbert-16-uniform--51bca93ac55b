module

public import Hilbert16.Flags.Variations.SingleBorder
public import Hilbert16.Flags.OutwardEstimate

@[expose] public section

/-! A single family of universal scenes suffices for the uniform
finite-order estimates on the outer flanks. -/

noncomputable section
open Set Filter Function Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.TargetFamily
open Response TrialSegment Implicit Gaussian Complexify Transfer
variable {α β γ ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {k : Filter γ}
  {f : Frame α} {n d : ℕ} {B A p C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β → Gaussian.Request ι d} {i j : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {P : L.TargetFamily m B (Y:=ι → ℂ)}

theorem common_fences {s : Set (Point n (ι→ℂ))} (he : s ∈ L.commonRim y bg B i p) :
    ∀ᶠ A in atTop, ∃ S ∈ l,∀ {β : Type} {m : Filter β} {d : ℕ} {C : ℝ}
      (P : L.TargetFamily m B (Y:=ι→ℂ)) {Q : β → Gaussian.Request ι d},
      (∀ᶠ x in m,P.anchor x ∈ S) → P.TargetJets bg Q → Gaussian.Request.Receding Q y C m → 2 ≤ d →
        ∀ᶠ x in P.fence i p A,P.point x ∈ s := by
  let U := allScenes L B y bg
  have hr : ∀ᶠ x in U.rim i p,U.point x ∈ s :=
    he
  filter_upwards [eventually_bind.mp (hr.filter_mono (U.fences i p))] with A hA
  rw [allScenes_fence] at hA
  obtain ⟨V,hV,W,hW,hVW⟩ := mem_inf_iff.mp hA
  obtain ⟨S,hS,hSW⟩ := mem_comap.mp hW
  refine ⟨S,hS,fun {β} {m} {d} {C} P {Q} ha h ht hd => ?_⟩
  obtain ⟨R,hR,hd⟩ := h.cubic ht hd
  have h₀ : P.fence i p A ≤ m := inf_le_left.trans inf_le_left
  filter_upwards [(hR.fence_collect hd i p A).eventually hV,ha.filter_mono h₀] with x hv ha
  have hw : P.capture R x ∈ W := hSW ha
  have hu : P.capture R x ∈ V ∩ W := ⟨hv,hw⟩
  rwa [← hVW] at hu

end Hilbert16.Flags.Layout.TargetFamily

namespace Hilbert16.Flags.Layout.Moving
open TargetFamily Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β}
  {f : Frame α} {n d k : ℕ} {M B A p U C : ℝ} {L : Layout f l n}
  {y : ι → ℝ} {Q : β × ℂ → Gaussian.Request ι d} {i : Fin (n+1)}
  {bg : Fin (n+1) → (ι → ℂ) → ℂ} {drift : Option ℝ} {T : L.Moving m A B U p drift}
  {P X : L.TargetFamily (T.points 0 (T.zone i)) B (Y:=ι→ℂ)}
local notation "ℛ" => T.points 0 (T.zone i)

variable [l.NeBot] {g : β × ℂ → Point n (ι→ℂ)}
    (hc : L.FreezeContext M y bg) (hp : 2 ≤ U)

include hc hp in
theorem common_flanks {s : Set (Point n (ι→ℂ))} (he : s ∈ L.commonRim y bg B i (U+1)) :
    ∀ᶠ A in atTop, ∃ S ∈ l,∀ {β : Type} {m : Filter β} {p : ℝ} {drift : Option ℝ}
      (T : L.Moving m A B U p drift) {g : β × ℂ → Point n (ι→ℂ)},
        (∀ᶠ x in m,T.a x ∈ S) → T.MasterTrial y bg i g → ∀ᶠ x in T.flank i 0,g x ∈ s := by
  filter_upwards [common_fences he,eventually_ge_atTop M] with A hA hu
  obtain ⟨S,hS,hA⟩ := hA
  refine ⟨S,hS,fun {β} {m} {p} {drift} T {g} ha h => ?_⟩
  obtain ⟨X,_,_,_,hd,hR,hr,he',he,hx⟩ := h.reaches_fence hc hp hu
  have ha' : ∀ᶠ x in T.points 0 (T.zone i),X.anchor x ∈ S := by
    filter_upwards [(T.anchor _ _).eventually ha,he'] with x ha he
    rw [he]
    exact ha
  filter_upwards [(hA X ha' hR hr hd).filter_mono he,hx] with x hx he using he ▸ hx

end Hilbert16.Flags.Layout.Moving

namespace Hilbert16.Flags.Layout
open Transfer
variable {α β ι H : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n q : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => TracePoint n (ι → ℂ) H
variable {drift : Option ℝ} (T : L.Moving m A B U p drift)
  (S : L.Outward bg y H) (W : Fin (n+1) → β × ℂ → ℂ) (Z : ℕ → β × ℂ → Point n (ι→ℂ))
attribute [local irreducible] sampleBorder

variable {T S W Z} [l.NeBot] (hc : L.FreezeContext M y bg) (hU : 2 ≤ U)
open Expansion
include hc hU

theorem Outward.common_estimate {D : Tree n Y (i.val+1)} (h : (S.commonJoint B i (U+1)).crosses D) (d : ℝ) :
    ∃ r>d,∀ᶠ A in atTop,∃ V ∈ l,∀ {β : Type} {m : Filter β} {p : ℝ} {drift : Option ℝ}
      (T : L.Moving m A B U p drift) {W : Fin (n+1) → β × ℂ → ℂ} {Z : ℕ → β × ℂ → X},
      (∀ᶠ x in m,T.a x ∈ V) → T.OutwardTest S W Z →
        Expansion.Estimate (T.flank i 0) (re ∘ W i) (Tree.crossingError (Z (i.val+1)) (Z i.val) (W i) D d) r := by
  obtain ⟨r,hr,he⟩ := D.support.right_gap d
  obtain ⟨C,hC⟩ := (Tree.crossing_iff _ _ _).mp h r
  change ∀ᶠ x in S.commonBand B i (U+1),‖Tree.crossingError TracePoint.before TracePoint.after (TracePhase i) D r x‖ ≤
    Real.exp (C-r*(TracePhase i x).re) at hC
  obtain ⟨V,hV,W₀,hW,hVW⟩ := mem_inf_iff.mp hC
  obtain ⟨s,hs,ht⟩ := mem_comap.mp hW
  have hu : ∀ᶠ x in S.pool i,x.before ∈ s → ‖Tree.crossingError TracePoint.before TracePoint.after (TracePhase i) D r x‖ ≤
      Real.exp (C-r*(TracePhase i x).re) := by
    filter_upwards [hV] with x hx hz
    have hw : x ∈ V ∩ W₀ := ⟨hx,ht hz⟩
    rwa [← hVW] at hw
  refine ⟨r,hr,?_⟩
  filter_upwards [Moving.common_flanks hc hU hs] with A hA
  obtain ⟨V,hV,hA⟩ := hA
  refine ⟨V,hV,fun {β} {m} {p} {drift} T {W} {Z} ha hh => ?_⟩
  obtain ⟨e,ht⟩ := hh.samples i
  refine ⟨C,?_⟩
  filter_upwards [hA T ha (hh.trials i),ht.eventually hu,hh.phase i] with x hx hu hz
  specialize hu hx
  simpa only [mem_ofPred_eq,Tree.crossingError,Collars.errorAt,comp_apply,Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,
    weight,he,hz,TracePhase] using hu

theorem Outward.common_decay {D : Tree n Y q} {Q : L.Register bg y} {J : Set Y}
    (h : (S.testing Q).panel.Fits J D) (hq : q ≤ n+1) (B : ℝ) :
    ∀ᶠ A in atTop,∃ V ∈ l,∀ {β : Type} {m : Filter β} {p : ℝ} {drift : Option ℝ}
      (T : L.Moving m A B U p drift) {W : Fin (n+1) → β × ℂ → ℂ} {Z : ℕ → β × ℂ → X},
      (∀ᶠ x in m,T.a x ∈ V) → T.OutwardTest S W Z → T.EdgeDecay W Z 0 D hq := by
  induction q with
  | zero => exact .of_forall fun _ => ⟨univ,univ_mem,fun {_} {_} {_} {_} _ {_} {_} _ _ => trivial⟩
  | succ q ih =>
    obtain ⟨r,hr,h₁⟩ := Outward.common_estimate (i:=top hq) hc hU (h.checked.2.1 _ (S.registered_common Q B (top hq) (hU.trans (lt_add_one U).le))) 0
    filter_upwards [h₁,ih (h.next 0) ((Nat.le_succ _).trans hq)] with A ha hb
    obtain ⟨V,hV,ha⟩ := ha
    obtain ⟨N,hN,hb⟩ := hb
    exact ⟨V ∩ N,inter_mem hV hN,fun {_} {_} {_} {_} T {_} {_} ht hh => ⟨⟨r,hr,ha T (ht.mono fun _ hv => hv.1) hh⟩,
      hb T (ht.mono fun _ hv => hv.2) hh⟩⟩

end Hilbert16.Flags.Layout
