module

public import Hilbert16.Flags.JointMotion

@[expose] public section

/-! Derivatives of an ambient coordinate recover the
formal speed in every row. -/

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


def coordRow (j : ι) (x : X) := x.2 j

theorem coordRow_sense (v : X) (j : ι) (x : X) : Response.sense L bg v (coordRow j) x = v.2 j := by
  change deriv (fun t : ℝ => x.2 j + t • (v.2 j)) 0 = _
  simpa using (((hasDerivAt_id (0:ℝ)).smul_const (v.2 j)).const_add (x.2 j)).deriv

theorem coordRow_tangent (T : GraphTangent n ι) (j : ι) :
    T.sense L bg (q+1) (coordRow j) = T.row q j := by
  ext x
  simp [GraphTangent.sense,coordRow_sense,Pi.single_apply]

def Coordinate (E : Tree n Y (n+1)) (j : ι) :=
  E.Clean ∧ E.centerValue = (fun b => b j) ∧
    ∀ i : Fin (n+1),(E.centralBranch (i.val+1)).root = coordRow j

variable {J K : Set (ι→ℂ)} {C H : L.Register bg y} {j : ι} {E : Tree n (ι→ℂ) (n+1)}

theorem Coordinate.carry (he : Coordinate E j) (hd : C.panel.Fits J E)
    (ht : C.panel.Transports H.panel J K (n+1)) :
    ∃ U,H.panel.Fits K U ∧ Coordinate U j := by
  obtain ⟨U,hu,h₁,_,h₂⟩ := ht _ hd
  obtain ⟨hc,hy,h₂⟩ := h₂ he.1
  exact ⟨U,hu,hc,hy.trans he.2.1,fun i => (h₂.branch h₁ i.isLt).trans (he.2.2 i)⟩

theorem Coordinate.velocity (he : Coordinate E j)
    (A : (P.motion L bg v).Derivative L bg E C J) (i : Fin (n+1)) (x : X) :
    (A.tree.centralBranch (i.val+1)).root x = P.speed L bg i v x j := by
  rw [A.rows _ i.isLt,GraphTangent.partialRow,he.2.2,coordRow_tangent];rfl

end Profile
end Hilbert16.Flags.Layout
