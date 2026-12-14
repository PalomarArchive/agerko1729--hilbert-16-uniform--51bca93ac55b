module

public import Hilbert16.Flags.ProfileCoordinate
public import Hilbert16.Flags.VelocityFront

@[expose] public section

/-! The ambient coordinates have compatible clean
representations already on the unrestricted initial tests. -/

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

open DiscEstimate
variable {J K : Set (ι→ℂ)} {C H : L.Register bg y} {j : ι} {E : Tree n (ι→ℂ) (n+1)}
    {a : ℂ} {W : Window a} {S : Set ℂ} {ξ : Sight L bg y i}
local notation "𝒟" => Tree.root (D.centralBranch (i.val+1))
local notation "δs" => (𝓝[>] (0:ℝ))
local notation "𝒥" => Tree.branch_fits

omit [Fintype ι] in
theorem ordinary_atom_row {k : ℕ} (hq : q ≤ n+1) (hk : k ≤ q) (g : Y→ℂ) :
    (Tree.atom hq 0 g).centralBranch k = Tree.atom (hk.trans hq) 0 g := by
  induction q with
  | zero =>
    have : k=0 := by omega
    subst k;rw [Tree.centralBranch_self]
  | succ q ih =>
    by_cases he : k=q+1
    · subst k;rw [Tree.centralBranch_self]
    rw [Tree.centralBranch_step _ (by omega),Tree.atom_next,ite_eq_left (by rfl)]
    exact ih _ (by omega)

def axisTree (n : ℕ) (j : ι) : Tree n Y (n+1) := Tree.atom le_rfl 0 (fun z => z j)

omit [Fintype ι] in
theorem axisTree_coord : Coordinate (axisTree n j) j := by
  refine ⟨Tree.clean_atom _ le_rfl _,by simp [axisTree,Tree.center_atom],fun i => ?_⟩
  rw [axisTree,ordinary_atom_row _ i.isLt,Tree.atom_root]
  ext x;simp [coordRow,Tree.atomFn]

theorem axisTree_first [l.NeBot] (hc : L.FreezeContext M y bg) (hJ : J ∈ 𝓝 (lift y)) :
    (Register.first L M bg y).panel.Fits J (axisTree n j) := by
  have ha : AnalyticOnNhd ℂ (fun z : Y => z j) J := fun z _ =>
    (ContinuousLinearMap.proj j : Y →L[ℂ] ℂ).analyticAt z
  have hb : BuiltAtoms le_rfl J (axisTree n j) := .atom 0 ha
  exact (hb.targetTree hc hJ).register

end Profile
end Hilbert16.Flags.Layout
