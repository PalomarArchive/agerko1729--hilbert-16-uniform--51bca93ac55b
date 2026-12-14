module

public import Hilbert16.Flags.ProfileAnchor

@[expose] public section

/-! The joint search and its quantitative uniqueness
property ignore the initial values of dependent scale slots. -/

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


variable {w : Point n (ι→ℂ)} {r : ℝ}
local notation "𝓡" => P.restore L bg q

def SameInput (L : Layout f l n) (u w : X) :=
  u.2 = w.2 ∧ ∀ j,¬L.dep j → u.1 j = w.1 j

omit [Fintype ι] in
theorem SameInput.root (h : SameInput L u w) : P.Root L bg q u b = P.Root L bg q w b := by
  unfold Root;rw [h.1,point_eq h.2 b]

theorem SameInput.restore (h : SameInput L u w) : 𝓡 u = 𝓡 w := by
  have he (a : Y) : P.Root L bg q u a = P.Root L bg q w a := h.root
  simp only [Profile.restore,he,h.1]

theorem SameInput.capture (h : SameInput L u w) (hu : P.Capture L bg q u r) : P.Capture L bg q w r := by
  let g := fun x => x+(u-w)
  have hg : Tendsto g (𝓝 w) (𝓝 u) := by simpa [g] using (tendsto_id (x:=𝓝 w)).add_const (u-w)
  have he (x : X) : SameInput L (g x) x := by
    refine ⟨?_,fun j hj => ?_⟩
    · change x.2+(u.2-w.2) = x.2;rw [h.1,sub_self,add_zero]
    change x.1 j+(u.1 j-w.1 j)=x.1 j;rw [h.2 j hj,sub_self,add_zero]
  have hh (x : X) : 𝓡 (g x) = 𝓡 x := (he x).restore
  refine ⟨?_,?_,?_⟩
  · change Tendsto 𝓡 (𝓝 w) (𝓝 (𝓡 w))
    rw [← h.restore]
    exact (hu.continuous.tendsto.comp hg).congr' (.of_forall hh)
  · filter_upwards [hg.eventually hu.near] with x hx
    rwa [hh,(he x).root] at hx
  filter_upwards [hg.eventually hu.unique] with x hx b hb hr
  rw [← (he x).root] at hr
  rw [← (he x).1] at hb
  exact (hx b hb hr).trans (hh x)

omit [Fintype ι] in
theorem joint_shift (a : α) (z : ℂ) (b v : Y) (c : ℂ) :
    SameInput L (lowerPoint i (L.jointPoint bg a (z,b+c • v))) (shift v (lowerPoint i (L.jointPoint bg a (z,b))) c) := by
  refine ⟨rfl,fun j hj => ?_⟩
  simp only [shift,lowerPoint,jointPoint,L.jointPath_free hj (fun _ _ => 0),comp_apply]

theorem joint_arc (a : α) (z : ℂ) (b v : Y) (c : ℂ) :
    P.arc L bg i v (L.jointPoint bg a (z,b)) c =
      L.jointPoint bg a (z,P.restore L bg (i.val+1) (lowerPoint i (L.jointPoint bg a (z,b+c • v)))) := by
  rw [arc,point,L.joint_rebuild,← (joint_shift a z b v c).restore]

end Profile
end Hilbert16.Flags.Layout
