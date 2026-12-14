module

public import Hilbert16.Flags.ProfileAdvance
public import Hilbert16.Flags.PivotWindow

@[expose] public section

/-! Regularity of each earlier pivot is tested at the
current solved inputs after projection along its predecessors. -/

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

open Implicit
variable {z : β → Point n (ι→ℂ)} {t : β → ℂ} {H : Site L i z t m}
    {c : ι→ℂ} {S : RowFormula n (ι→ℂ)}
local notation "𝒙" => lowerPoint i ∘ z
local notation "𝒛" => (fun a => ((𝒙) a,(0:ℂ)))
local notation "𝓜" => H.masks
local notation "𝓡" => P.restore L bg (i.val+1)
local notation "𝓚" => pivot L bg (i.val+1) D v 𝓡


open DiscEstimate

def Each (C : Profile n ι → Y → Tree n Y (n+1) → Prop) : Profile n ι → Prop
  | .empty => True
  | .step Q d E => Each C Q ∧ C Q d E

omit [Fintype ι] in
theorem Each.mono {C K : Profile n ι → Y → Tree n Y (n+1) → Prop}
    (h : P.Each C) (hg : ∀ Q d E,C Q d E → K Q d E) : P.Each K := by
  induction P with
  | empty => trivial
  | step P v D ih => exact ⟨ih h.1,hg _ _ _ h.2⟩

def safe {a : ℂ} (W : Window a) : Set ℂ := W.domain ∩ {c | ‖a‖/2 < ‖c‖}

theorem safe_mem {a : ℂ} (W : Window a) : safe W ∈ 𝓝 a :=
  inter_mem W.near (continuous_norm.continuousAt.tendsto.eventually_const_lt (half_lt_self (norm_pos_iff.mpr W.unit)))

def slope (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (v : Y) (D : Tree n Y (n+1)) (i : Fin (n+1)) := (P.motion L bg v).partialRow L bg D (i.val+1)

def Guarded (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (i : Fin (n+1)) (z : β → X) (t : β → ℂ) (m : Filter β) :=
  P.Each fun Q d E => (∃ S,samples L i z t bg (E.centralBranch (i.val+1)).root S m) ∧
    ∃ a,∃ W : Window a,∀ᶠ x in m,Q.slope L bg d E i (z x) ∈ safe W

theorem safe_bounded {a : ℂ} {W : Window a} {g : β → ℂ} (hg : ∀ᶠ x in m,g x ∈ safe W) :
    (∀ᶠ x in m,g x ≠ 0) ∧ ∀ᶠ x in m,‖(g x)⁻¹‖ ≤ (‖a‖/2)⁻¹ := by
  have ht := half_pos (norm_pos_iff.mpr W.unit)
  refine ⟨hg.mono fun _ h => norm_pos_iff.mp (ht.trans h.2),?_⟩
  filter_upwards [hg] with x hx
  rw [norm_inv];exact inv_anti₀ ht hx.2.le

theorem Guarded.agree (h : P.Guarded L bg i z t m) :
    ∀ᶠ r in m,∀ᶠ w in 𝓝 (lowerPoint i (z r)),∀ x x',L.Balanced bg x → L.Balanced bg x' →
      lowerPoint i x = w → lowerPoint i x' = w → (P.solves (i.val+1) x ↔ P.solves (i.val+1) x') := by
  induction P with
  | empty => exact .of_forall fun _ => .of_forall fun _ _ _ _ _ _ _ => Iff.rfl
  | step P v D ih =>
    obtain ⟨S,hs⟩ := h.2.1
    obtain ⟨a,_,C,hc⟩ := hs 0
    filter_upwards [ih h.1,hc] with r hr hc
    filter_upwards [hr,hc.reads] with w hw hh x x' hb hb' he he'
    simp only [solves,hw x x' hb hb' he he',hh _ hb he,hh _ hb' he']

end Profile
end Hilbert16.Flags.Layout
