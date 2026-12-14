module

public import Hilbert16.Flags.ProfileFlex

@[expose] public section

/-! Regenerated slots can be changed before solving any
stage. All latent equations depend only on the
independent slots and the solved ordinary variables. -/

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

omit [Fintype ι] in
theorem point_eq (he : ∀ j,¬L.dep j → u.1 j = w.1 j) (b : Y) :
    point L bg u b = point L bg w b := by
  have h := L.lower_rebuild (bg:=bg) (u:=(u.1,b)) (v:=(w.1,b)) (i:=Fin.last n) (fun j _ => he j) rfl
  refine Prod.ext (funext fun j => ?_) rfl
  have ht := congrArg (fun x => x.1 j) h
  simpa only [lowerPoint,ite_eq_left (Fin.le_last j),point] using ht

omit [Fintype ι] in
theorem Root.relocate (h : P.Root L bg q u b) (he : ∀ j,¬L.dep j → u.1 j = w.1 j)
    (hw : w.2-u.2 ∈ P.offsets) : P.Root L bg q w b :=
  ⟨(h.change hw).1,(point_eq he b) ▸ h.2⟩

theorem Capture.relocate (h : P.Capture L bg q u r) (hs : P.Section L bg q w (𝓡 u) s)
    {a d : β → Point n (ι→ℂ)} (ha : Tendsto a m (𝓝 u)) (hd : Tendsto d m (𝓝 w))
    (he : ∀ᶠ x in m,(∀ j,¬L.dep j → (a x).1 j = (d x).1 j) ∧ (d x).2-(a x).2 ∈ P.offsets) :
    𝓡 ∘ a =ᶠ[m] s ∘ d := by
  refine hs.identical d hd _ (h.continuous.tendsto.comp ha) ?_
  filter_upwards [he,ha.eventually h.near] with x hx hz
  exact hz.relocate hx.1 hx.2

theorem Capture.translate (h : P.Capture L bg q u r) (hs : P.Section L bg q w (𝓡 u) s)
    (he : ∀ j,¬L.dep j → u.1 j = w.1 j) (hw : w.2 = 𝓡 u) :
    𝓡 =ᶠ[𝓝 u] fun x => s (x+(w-u)) := by
  have ht : Tendsto (fun x => x+(w-u)) (𝓝 u) (𝓝 w) := by
    simpa using (tendsto_id (x:=𝓝 u)).add_const (w-u)
  refine h.relocate hs tendsto_id ht (.of_forall fun x => ⟨?_,?_⟩)
  · intro j hj;simp only [Prod.fst_add,Prod.fst_sub,Pi.add_apply,Pi.sub_apply,he j hj,sub_self,add_zero]
  simpa only [id_eq,Prod.snd_add,Prod.snd_sub,add_sub_cancel_left,hw] using h.here.1

def arc (P : Profile n ι) (L : Layout f l n) (bg : Fin (n+1) → (ι→ℂ) → ℂ)
    (i : Fin (n+1)) (v : Y) (x : X) (t : ℂ) :=
  point L bg x (P.restore L bg (i.val+1) (shift v (lowerPoint i x) t))

theorem arc_free (u : X) (t : ℂ) (j : Fin (n+1)) (hj : ¬L.dep j) :
    (shift v (lowerPoint i u) t).1 j = (lowerPoint i (P.arc L bg i v u t)).1 j := by
  change (if j ≤ i then u.1 j else 0) = (if j ≤ i then L.regenerated bg j _ else 0)
  rw [L.regenerated_free bg hj]

end Profile
end Hilbert16.Flags.Layout
