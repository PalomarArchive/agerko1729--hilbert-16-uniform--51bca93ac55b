module

public import Hilbert16.Flags.Outward
public import Hilbert16.Flags.Segment.Master
public import Hilbert16.Flags.Spans.Edge

@[expose] public section

/-! Uniform transfer of each finite flank estimate and of
the positive surplus on every central flank. -/

noncomputable section
open Function Set Filter Topology Complex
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

structure Moving.OutwardTest : Prop where
  trials : ∀ i,T.MasterTrial y bg i (Z (i.val+1))
  phase : ∀ i,W i =ᶠ[T.flank i 0] coord i ∘ Z (i.val+1)
  samples : ∀ i,∃ e : β × ℂ → H,Tendsto (fun x => (⟨Z (i.val+1) x,Z i.val x,e x⟩ : Ω)) (T.flank i 0) (S.pool i)

variable {T S W Z} [l.NeBot] (hc : L.FreezeContext M y bg) (hU : 2 ≤ U)
open Expansion
include hc hU

theorem Outward.estimate {D : Tree n Y (i.val+1)} (h : (S.joint i).crosses D) (d : ℝ) (B : ℝ) :
    ∃ r>d,∀ᶠ A in atTop,∃ V ∈ l,∀ {β : Type} {m : Filter β} {p : ℝ} {drift : Option ℝ}
      (T : L.Moving m A B U p drift) {W : Fin (n+1) → β × ℂ → ℂ} {Z : ℕ → β × ℂ → X},
      (∀ᶠ x in m,T.a x ∈ V) → T.OutwardTest S W Z →
        Expansion.Estimate (T.flank i 0) (re ∘ W i) (Tree.crossingError (Z (i.val+1)) (Z i.val) (W i) D d) r := by
  obtain ⟨r,hr,he⟩ := D.support.right_gap d
  obtain ⟨C,hC⟩ := (Tree.crossing_iff _ _ _).mp h r
  change ∀ᶠ x in S.band i,‖Tree.crossingError TracePoint.before TracePoint.after (TracePhase i) D r x‖ ≤
    Real.exp (C-r*(TracePhase i x).re) at hC
  obtain ⟨s,hs,hu⟩ := S.condition hC
  refine ⟨r,hr,?_⟩
  filter_upwards [Moving.uniform_flanks hc hU hs B] with A hA
  obtain ⟨V,hV,hA⟩ := hA
  refine ⟨V,hV,fun {β} {m} {p} {drift} T {W} {Z} ha hh => ?_⟩
  obtain ⟨e,ht⟩ := hh.samples i
  refine ⟨C,?_⟩
  filter_upwards [hA T ha (hh.trials i),ht.eventually hu,hh.phase i] with x hx hu hz
  specialize hu hx
  simpa only [mem_ofPred_eq,Tree.crossingError,Collars.errorAt,comp_apply,Pi.sub_apply,Finset.sum_apply,Pi.mul_apply,
    weight,he,hz,TracePhase] using hu

theorem Outward.edge_decay {D : Tree n Y q} {Q : L.Register bg y} {J : Set Y}
    (h : (S.register Q).panel.Fits J D) (hq : q ≤ n+1) (B : ℝ) :
    ∀ᶠ A in atTop,∃ V ∈ l,∀ {β : Type} {m : Filter β} {p : ℝ} {drift : Option ℝ}
      (T : L.Moving m A B U p drift) {W : Fin (n+1) → β × ℂ → ℂ} {Z : ℕ → β × ℂ → X},
      (∀ᶠ x in m,T.a x ∈ V) → T.OutwardTest S W Z → T.EdgeDecay W Z 0 D hq := by
  induction q with
  | zero => exact .of_forall fun _ => ⟨univ,univ_mem,fun {_} {_} {_} {_} _ {_} {_} _ _ => trivial⟩
  | succ q ih =>
    obtain ⟨r,hr,h₁⟩ := Outward.estimate (i:=top hq) hc hU (h.checked.2.1 _ (S.registered Q (top hq))) 0 B
    filter_upwards [h₁,ih (h.next 0) ((Nat.le_succ _).trans hq)] with A ha hb
    obtain ⟨V,hV,ha⟩ := ha
    obtain ⟨N,hN,hb⟩ := hb
    exact ⟨V ∩ N,inter_mem hV hN,fun {_} {_} {_} {_} T {_} {_} ht hh => ⟨⟨r,hr,ha T (ht.mono fun _ hv => hv.1) hh⟩,
      hb T (ht.mono fun _ hv => hv.2) hh⟩⟩

end Hilbert16.Flags.Layout


