module

public import Hilbert16.Flags.Variations.OrdinaryReady
public import Hilbert16.Flags.Variations.Direction
public import Hilbert16.Flags.ProfileSection

@[expose] public section

/-! The terminal nearest solution depends only on the ordinary
argument. A differentiable terminal section has projected velocity. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout.Profile
open Transfer Complexify Response GraphTangent
variable {α ι : Type} [Fintype ι] {l : Filter α} {f : Frame α} {n : ℕ}
    {L : Layout f l n} {bg : Fin (n+1) → (ι → ℂ) → ℂ}
    {P : Profile n ι} {v w y : ι → ℂ} {D : Tree n (ι → ℂ) (n+1)}
local notation "Y" => (ι → ℂ)
local notation "X" => Point n (ι → ℂ)

def ordinary (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (a : Y) : Y :=
  P.restore L bg 0 (0,a)

variable {x : Point n (ι→ℂ)} {s : Point n (ι→ℂ) → (ι→ℂ)}

theorem OrdinaryReady.root_iff (h : P.OrdinaryReady y) (x : X) (v : Y) :
    P.Root L bg 0 x v ↔ P.Root L bg 0 (0,x.2) v :=
  and_congr_right fun _ => h.same rfl

theorem OrdinaryReady.restore_eq (h : P.OrdinaryReady y) (x : X) :
    P.restore L bg 0 x = P.ordinary L bg x.2 := by
  unfold ordinary restore
  congr 2
  funext u
  rw [h.root_iff x]

omit [Fintype ι] in
theorem OrdinaryReady.pivot_eq (h : D.Clean) (v : Y) (s : X → Y) :
    pivot L bg 0 D v s = D.centerValue ∘ s ∘ uncurry (shift v) := by
  funext u
  exact zero_branch_eq h _

theorem OrdinaryGuard.derivative (h : P.OrdinaryGuard (s x))
    (ha : DifferentiableAt ℂ s x) (hs : ∀ᶠ z in 𝓝 x,P.Root L bg 0 z (s z)) (d : X) :
    fderiv ℂ s x d = P.tipMap (s x) d.2 := by
  let r := fun a : X => point L bg a (s a)
  have hd := ha.hasFDerivAt.restrictScalars ℝ
  have hm : ∀ᶠ a in 𝓝 x,P.solves 0 (r a) := hs.mono fun _ hx => hx.2
  have hh : P.OnTip L bg (s x) (fderiv ℝ s x d) := h.onTip (r:=r) hd.differentiableAt hm
  rw [hd.fderiv] at hh
  have he := direction_offset (hd.sub (hasFDerivAt_snd (𝕜:=ℝ))) (hs.mono fun _ h => h.1) d
  exact hh.project he

end Hilbert16.Flags.Layout.Profile


