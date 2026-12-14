module

public import Hilbert16.Flags.ProfileMidLink
public import Hilbert16.Flags.ProfileTipLink
public import Hilbert16.Flags.ProfileRecord

@[expose] public section

/-! Substitution on a whole implicit profile. The old
transition may be tested by restriction or by its estimates
directly, so the two sets of tests may have different indices. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer Complexify Response
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {M A B U p : ℝ} {i : Fin (n+1)} {bg : Fin (n+1) → (ι → ℂ) → ℂ} {y : ι → ℝ}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)
local notation "Ω" => Point n (ι → ℂ) → ℂ
open scoped Classical
namespace Profile
variable {P : Profile n ι} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
    {q : ℕ} {u : Point n (ι→ℂ)} {b : ι→ℂ} {s : Point n (ι→ℂ) → (ι→ℂ)}

open TrialSegment Implicit
variable {F : (ι→ℂ) →L[ℂ] ℂ} {C : L.Register bg y} {J : Set (ι→ℂ)}
    {j : Junction n (ι→ℂ)} {e : Filter (j.ι × ℂ)}
local notation "T" => (P.motion L bg v)
local notation "𝒟" => (fun q => Tree.root (D.centralBranch q))
local notation "U" => (Complex.re ∘ j.phase)
local notation "Γ" => (fun x => P.swing L bg i v (j.after x))
local notation "Δ" => (fun x => stride F (j.before x) (j.after x))
local notation "γ" => (fun x => P.arc L bg (prev i) v (j.after x))
local notation "W" => (j.phase ∘ Prod.fst)

variable {H : L.Register bg y} {K : Set (ι→ℂ)}

structure Crossed (P : Profile n ι) (C : L.Register bg y) (J : Set Y)
    (v : Y) (D : Tree n Y (n+1)) (F : Y →L[ℂ] ℂ) (i : Fin (n+1)) (j : Junction n Y) : Prop where
  earlier : P.retie L bg i v F j ∈ (C.panel.closure J).casesAt i.val
  chord : P.ChordTest C J v D F i j
  upper : Tendsto (Prod.snd ∘ j.before) j.l (𝓝 (lift y))
  lower : Tendsto (Prod.snd ∘ j.after) j.l (𝓝 (lift y))
  roots : ∀ᶠ x in j.l,(D.centralBranch (i.val+1)).root (j.before x) = 0 ∧ (D.centralBranch i.val).root (j.after x) = 0

def Across (P : Profile n ι) (C H : L.Register bg y) (J : Set Y)
    (v : Y) (D : Tree n Y (n+1)) (F : Y →L[ℂ] ℂ) :=
  (∀ i : Fin (n+1),C.panel.fields (i.val+1) ≤ H.panel.fields (i.val+1)) ∧
  ∀ i,∀ j ∈ H.edge i.val,P.Crossed C J v D F i j

theorem Across.transport (h : P.Across C H J v D F)
    (hd : ∀ q ≤ n+1,C.panel.Differentiates J ((T).sense L bg) (T).atTip q)
    (hu : C.panel.Fits J D) (hc : D.Clean) (hi : (T).UnitSlopes L bg D C J)
    (hy : lift y ∈ J) (hk : K ⊆ J) : ∀ q ≤ n+1,C.panel.Transports H.panel J K q := by
  intro q hq E he
  have hz : (C.panel.closure J).Transports H.panel J K q := by
    apply Panels.carry hk
    · intro s hs
      cases s with
      | zero => exact fun _ _ => H.fields_zero
      | succ s => exact h.1 ⟨s,by omega⟩
    intro s hs
    let i : Fin (n+1) := ⟨s,by omega⟩
    have h₁ : s+1 ≤ n+1 := by omega
    have h₂ : s ≤ n+1 := by omega
    refine Panels.interface_of_trials («U»:=D.centralBranch (s+1)) (hd s h₂).closure
      (Tree.branch_fits hu h₁).closure (hc.branch h₁) ?_ ?_
    · rw [D.centralBranch_next h₁,Panels.closure_ring]
      obtain ⟨A,hA,_,ha⟩ := hi.row s h₂
      exact ⟨A,hA,ha⟩
    intro j hj
    have hx := h.2 i j hj
    exact hx.chord.trial hx.earlier (stride_rate hx.upper hx.lower) (hi.tip _ hy) hx.roots
  exact hz E he.closure

end Profile
end Hilbert16.Flags.Layout
