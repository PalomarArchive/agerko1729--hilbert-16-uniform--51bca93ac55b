module

public import Hilbert16.Flags.JointLift

@[expose] public section

/-! An input can move within the span of the already
solved directions. The same root is then selected, with a smaller
admissible radius. -/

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


variable {w : Point n (ι→ℂ)} {r R : ℝ}
local notation "𝓡" => P.restore L bg q

theorem Capture.retain (h : P.Capture L bg q u r)
    (he : ∀ j,¬L.dep j → u.1 j = w.1 j) (ho : w.2-u.2 ∈ P.offsets)
    (hr : R+‖w.2-u.2‖ ≤ r) (hh : ‖𝓡 u-w.2‖ < R) :
    𝓡 w = 𝓡 u ∧ P.Capture L bg q w R := by
  let g := fun x => x+(u-w)
  have hw : g w = u := by simp [g]
  have hc : Continuous g := continuous_id.add continuous_const
  have ht : Tendsto g (𝓝 w) (𝓝 u) := by rw [←hw];exact hc.continuousAt
  have hf (x : X) (j) (hj : ¬L.dep j) : (g x).1 j = x.1 j := by
    change x.1 j + (u.1 j - w.1 j) = _
    rw [he j hj,sub_self,add_zero]
  have hm (x : X) : x.2-(g x).2 = w.2-u.2 := by change x.2-(x.2+(u.2-w.2)) = _;abel
  have hv (x : X) : x.2-(g x).2 ∈ P.offsets := (hm x).symm ▸ ho
  have hu (x : X) : (g x).2-x.2 ∈ P.offsets := by
    simpa using offset_sub (P.offset_zero) (hv x)
  have ha : ∀ᶠ x in 𝓝 w,P.Root L bg q x (𝓡 (g x)) :=
    (ht.eventually h.near).mono fun x h => h.relocate (hf x) (hv x)
  have hb : ∀ᶠ x in 𝓝 w,∀ b,‖b-x.2‖ ≤ R → P.Root L bg q x b → b = 𝓡 (g x) := by
    filter_upwards [ht.eventually h.unique] with x hx b hb hd
    apply hx _ _ (hd.relocate (fun j hj => (hf x j hj).symm) (hu x))
    have he := dist_triangle b x.2 (g x).2
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,hm] at he
    exact he.trans ((add_le_add_left hb _).trans hr)
  have hx := capture_of_bound (h.continuous.comp_of_eq hc.continuousAt hw)
    (by simpa only [comp_apply,hw] using hh) ha hb
  exact ⟨hx.1.eq_of_nhds.trans (congrArg _ hw),hx.2⟩

end Profile
end Hilbert16.Flags.Layout
