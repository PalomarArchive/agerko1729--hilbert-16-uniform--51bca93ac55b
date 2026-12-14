module

public import Hilbert16.Flags.Variations.Guards
public import Hilbert16.Flags.GapTargets

@[expose] public section

/-! Decay of the difference between adjacent implicit solutions,
measured in the scale of the higher restored input. -/

noncomputable section
open Function Set Filter Topology Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify
variable {α β ι : Type} [Fintype ι] {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {bg : Fin (n+1) → (ι→ℂ) → ℂ} {i : Fin (n+1)}
    {P : Profile n ι} {y : ι→ℝ} {v : ι→ℂ} {D : Tree n (ι→ℂ) (n+1)}
local notation "Y" => (ι→ℂ)
local notation "X" => Point n (ι→ℂ)

variable {A p B : ℝ}

def Gap (P : Profile n ι) (bg : Fin (n+1) → Y → ℂ)
    (T : L.TargetFamily m B («Y»:=ι→ℂ)) (i : Fin (n+1)) (e : Filter β) :=
  ∃ t>0,∃ C,∀ᶠ x in e,
    ‖(P.regained bg T i x).2-(P.regained bg T (prev i) x).2‖ ≤ Real.exp (C-t*height i (P.regained bg T i x))

def Gaps (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (y : ι→ℝ) (A p : ℝ) (bounds : ℝ → ℝ := id) :=
  ∃ d > 0,∀ {β : Type} {m : Filter β} {B : ℝ} (T : L.TargetFamily m (bounds B) («Y»:=ι→ℂ))
    (φ : β → ℂ → Y),P.Origin bg y T φ d → ∀ i,i ≠ 0 → ∀ᶠ δ in 𝓝[>] (0:ℝ),
      P.Gap bg T i (T.overlap A p i δ)

theorem Gap.mono {T : L.TargetFamily m B («Y»:=ι→ℂ)} {e e' : Filter β}
    (h : P.Gap bg T i e) (he : e' ≤ e) : P.Gap bg T i e' := by
  obtain ⟨t,ht,C,hC⟩ := h
  exact ⟨t,ht,C,hC.filter_mono he⟩

theorem empty_gaps {bounds : ℝ → ℝ} : (Profile.empty : Profile n ι).Gaps L bg y A p bounds := by
  refine ⟨1,one_pos,?_⟩
  intro β m B T φ _ i _
  refine .of_forall fun _ => ⟨1,one_pos,0,.of_forall fun x => ?_⟩
  have ht (j) : (Profile.empty.regained bg T j x).2 = T.ord x := by
    exact (Section.empty (L:=L) (bg:=bg) (q:=j.val+1) (u:=lowerPoint j (proposed bg T x))).canonical.eq_of_nhds
  rw [ht,ht,sub_self,norm_zero];exact (Real.exp_pos _).le

end Hilbert16.Flags.Layout.Profile

