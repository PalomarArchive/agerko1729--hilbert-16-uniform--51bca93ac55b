module

public import Hilbert16.Flags.ProfileRetain

@[expose] public section

/-! Centred shifts of a scalar solve combine additively
when there is enough room for the two corrections. -/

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


variable {d w : ℂ} {r e : ℝ}
local notation "𝒂" => (P.arc L bg i v u)
local notation "𝒖" => (shift v (lowerPoint i u))
local notation "𝓡" => P.restore L bg (i.val+1)

def SafeShift (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → Y → ℂ) (i : Fin (n+1))
    (v : Y) (u : X) (r e : ℝ) (d : ℂ) :=
  let a := shift v (lowerPoint i u) d
  P.Capture L bg (i.val+1) a r ∧ ‖P.restore L bg (i.val+1) a - a.2‖ ≤ e

theorem SafeShift.change (hd : P.SafeShift L bg i v u r e d)
    (hw : P.SafeShift L bg i v u r e (d+w)) (he : 4*e ≤ r) :
    P.arc L bg i v (𝒂 d) w = 𝒂 (d+w) ∧
      P.Capture L bg (i.val+1) (shift v (lowerPoint i (𝒂 d)) w) (3*e) := by
  let a := 𝒖 (d+w)
  let b := shift v (lowerPoint i (𝒂 d)) w
  have hp : ∀ j,¬L.dep j → (𝒂 d).1 j = u.1 j := fun j hj => L.regenerated_free bg hj _
  have hf : ∀ j,¬L.dep j → a.1 j = b.1 j := fun j hj => arc_free u d j hj
  have hb : b.2-a.2 = 𝓡 (𝒖 d) - (𝒖 d).2 := by
    change 𝓡 (𝒖 d) + w • v - (u.2+(d+w) • v) = 𝓡 (𝒖 d) - (u.2+d • v)
    rw [add_smul];abel
  have ho : b.2-a.2 ∈ P.offsets := hb.symm ▸ hd.1.here.1
  have hn : ‖b.2-a.2‖ ≤ e := by rw [hb];exact hd.2
  have hz : 𝓡 b = 𝓡 a ∧ P.Capture L bg (i.val+1) b (3*e) := by
    by_cases h0 : 0 < e
    · apply hw.1.retain hf ho (by linarith)
      have h := dist_triangle (𝓡 a) a.2 b.2
      rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,norm_sub_rev a.2 b.2] at h
      have hw' : ‖𝓡 a-a.2‖ ≤ e := hw.2
      linarith
    have hh : SameInput L a b := ⟨(sub_eq_zero.mp (norm_le_zero_iff.mp (hn.trans (le_of_not_gt h0)))).symm,hf⟩
    have hc := hh.capture hw.1
    refine ⟨hh.restore.symm,hc.continuous,hc.near,?_⟩
    filter_upwards [hc.unique] with x hx k hk
    exact hx k (hk.trans (by linarith [norm_nonneg (b.2-a.2)]))
  refine ⟨?_,hz.2⟩
  change point L bg (𝒂 d) (𝓡 b) = point L bg u (𝓡 a)
  rw [hz.1,point_eq hp]

end Profile
end Hilbert16.Flags.Layout
