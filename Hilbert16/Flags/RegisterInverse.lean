module

public import Hilbert16.Flags.SightCompact

@[expose] public section

/-! Inversion uses control on the central branch at each
active sector and incoming child. Other coefficients
can still have signed asymptotic supports. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ
namespace Register
variable (C : L.Register bg y) (S : Set ℂ) {q : ℕ} {J : Set (ι→ℂ)} {D : Tree n (ι→ℂ) q}

def Inside : {q : ℕ} → Tree n (ι→ℂ) q → Prop
  | 0,_ => True
  | q+1,D => (∀ (i : Fin (n+1)),i.val = q → ∀ s ∈ C.active i,s.Inside D.root S) ∧
      (∀ j ∈ C.edge q,∃ K ⊆ S,IsCompact K ∧ ∀ᶠ z in j.l,(D.next 0).root (j.after z) ∈ K) ∧
      Inside (D.next 0)

variable {C S}

def single : ℂ →L[ℂ] (Unit → ℂ) := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℂ ℂ)

theorem Inside.operands (h : C.Inside S D) (hd : C.panel.Fits J D) :
    C.panel.Operands (single '' S) (fun _ : Unit => D) := by
  induction q with
  | zero => exact fun _ _ => C.fields_zero
  | succ q ih =>
    refine ⟨fun g hg => ?_,fun j hj => ?_,ih h.2.2 (hd.next 0)⟩
    · refine C.fields_iff.mpr fun i hi s hs => ?_
      have he := (C.fields_iff.mp hd.root) i hi s hs
      have ht : AnalyticOnNhd ℂ (g ∘ single) S :=
        fun t ht => (hg _ (mem_image_of_mem _ ht)).comp (single.analyticAt _)
      exact he.operate (h.1 i (Nat.succ.inj hi) s hs) ht
    obtain ⟨K,hK,ha,he⟩ := h.2.1 j hj
    exact ⟨_,image_mono hK,ha.image single.continuous,he.mono fun _ hx => mem_image_of_mem single hx⟩

theorem Inside.apply (h : C.Inside S D) (hd : C.panel.Fits J D) (hc : D.Clean)
    (ht : MapsTo D.centerValue J S) {g : ℂ → ℂ} (hg : AnalyticOnNhd ℂ g S) :
    ∃ E : Tree n Y q,C.panel.Fits J E ∧ E.Clean ∧ E.root = g ∘ D.root ∧ E.centerValue = g ∘ D.centerValue := by
  let p : (Unit → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj ()
  let T := fun _ : Unit => D
  have hT : MapsTo (Tree.tipFeed T) J (single '' S) := by
    intro y hy
    rw [Tree.center_feed]
    exact mem_image_of_mem single (ht hy)
  have hp : AnalyticOnNhd ℂ (g ∘ p) (single '' S) := by
    rintro _ ⟨z,hz,rfl⟩
    exact (hg _ hz).comp_of_eq (p.analyticAt _) rfl
  have hu := Panels.Fits.operation (D:=T) (fun _ => hd) (fun _ => hc) hT (h.operands hd) hp
  refine ⟨_,hu,Tree.operation_clean ..,?_,?_⟩
  · rw [Tree.operation_root];rfl
  ext z
  rw [Tree.center_operation,comp_apply,Tree.center_feed]
  rfl

theorem Inside.inverse (h : C.Inside {z | z ≠ 0} D) (hd : C.panel.Fits J D) (hc : D.Clean)
    (ht : ∀ z ∈ J,D.centerValue z ≠ 0) :
    (D.root)⁻¹ ∈ C.panel.ring J q := by
  obtain ⟨E,hE,_,he,_⟩ := h.apply hd hc ht (g:=Inv.inv) (fun _ h => analyticAt_id.inv h)
  exact ⟨E,hE,he⟩

end Register
end Hilbert16.Flags.Layout
