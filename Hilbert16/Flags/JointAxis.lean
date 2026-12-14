module

public import Hilbert16.Flags.JointAccuracy

@[expose] public section

/-! When the imaginary height vanishes, restoring a new
pivot leaves the centre fixed. -/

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

open Deck TargetFamily
variable {T : L.TargetFamily m B («Y»:=ι→ℂ)} {φ : β → ℂ → ι→ℂ} {d k : ℕ}
local notation "𝒞" => (fun x => request d (φ x) (T.place x) (T.ord x))

variable {r s : ℕ} {e : Filter β}
local notation "𝒂" => proposed bg T
local notation "𝒃" => P.regained bg T i
local notation "𝓕" => Tree.root (D.centralBranch (i.val+1))
local notation "R" => T.heightPow
local notation "Γ" => (uncurry (fun x => P.arc L bg i v (𝒂 x)))


theorem Accurate.solves {H : Site L i (P.regained bg T i) T.place e}
    (ha : ∀ᶠ x in e,P.Accurate bg T i r k x)
    (hh : Active H bg (lift y)) (hg : P.Guarded L bg i 𝒃 T.place e) :
    ∀ᶠ x in e,P.solves (i.val+1) (𝒃 x) := by
  filter_upwards [ha,hh.exacts,hg.agree] with x ha hh he
  have hz := ha.1.near.self_of_nhds
  have hb : point L bg (𝒂 x) (𝒃 x).2 = 𝒃 x := L.joint_rebuild ..
  have h₁ := lower_point L bg (𝒂 x) (𝒃 x).2 i
  rw [hb] at h₁
  exact (he.self_of_nhds _ _ (L.rebuild_balanced bg _) hh h₁ rfl).mp hz.2

omit [Fintype ι] in
theorem height_zero {x : β} (hx : (T.place x).im = 0) (d : ℕ) : R d x = 0 := by
  simp [heightPow,hx]

theorem accurate_axis (hw : P.Inspected bg T i v D y e)
    (ha : ∀ᶠ x in e,P.Accurate bg T i r d x)
    (hz : ∀ᶠ x in e,‖𝓕 (𝒃 x)‖ ≤ R d x)
    (ht : ∀ᶠ x in e,(T.place x).im = 0) :
    ∀ᶠ x in e,(P.step v D).Accurate bg T i s k x := by
  obtain ⟨⟨H,hh⟩,hg,-⟩ := hw
  have hs : ∀ᶠ x in e,(P.step v D).solves (i.val+1) (𝒃 x) := by
    filter_upwards [Accurate.solves ha hh hg.1,hz,ht] with x hs hz ht
    rw [height_zero ht d] at hz
    exact ⟨hs,norm_le_zero_iff.mp hz⟩
  filter_upwards [(hg.healthy hh hs).localRoot,ha,ht] with x hs ha ht
  have he : (𝒃 x).2 = T.ord x := sub_eq_zero.mp (norm_le_zero_iff.mp (ha.2.trans_eq (height_zero ht d)))
  have hb : 𝒃 x = 𝒂 x := congrArg (fun b => L.jointPoint bg (T.anchor x) (T.place x,b)) he
  rw [hb] at hs
  unfold Accurate
  rw [height_zero ht s,height_zero ht k]
  exact ⟨hs.capture,norm_le_zero_iff.mpr (sub_eq_zero.mpr hs.base)⟩

end Profile
end Hilbert16.Flags.Layout
