module

public import Hilbert16.Insertion.Open

@[expose] public section

/-! The node functions in independent variables after an insertion. -/

noncomputable section
open Function Set Filter Topology
open scoped Classical
namespace Hilbert16.Insertion
open Flags
variable {α : Type} {f : Frame α}

theorem affine {u : α → ℝ} (hu : u ∈ Submodule.span ℝ (insert 1 (↑f.ordinary : Set (α → ℝ)))) :
    ∃ (L : Y f →L[ℝ] ℝ) (b : ℝ), ∀ a, u a = L (read f a).2 + b := by
  induction hu using Submodule.span_induction with
  | mem z hz =>
    rcases hz with rfl | hz
    · exact ⟨0,1,fun _ => by simp⟩
    exact ⟨ContinuousLinearMap.proj (⟨z,hz⟩ : ↥f.ordinary),0,fun _ => (add_zero _).symm⟩
  | zero => exact ⟨0,0,fun _ => by simp⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨L,b,h⟩ := ha
    obtain ⟨M,c,k⟩ := hb
    exact ⟨L+M,b+c,fun _ => by simp only [Pi.add_apply,h,k,add_apply]; ring⟩
  | smul a _ _ hz =>
    obtain ⟨L,b,h⟩ := hz
    exact ⟨a • L,a*b,fun _ => by simp only [Pi.smul_apply,h,smul_apply,smul_eq_mul]; ring⟩

structure System (α : Type) where
  f : Frame α
  x : ℕ → α
  n : ℕ
  M : Layout f (map x atTop) n
  full : Full f (map x atTop)

namespace System
variable (D : System α)

def start {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Elimination.Flagged a) : System (ι → ℝ) :=
  ⟨C.frame,a ∘ C.σ,C.n,C.layout,initial C⟩

def F := read D.f ∘ D.x
def node (j : Fin (D.n+1)) := (representatives D.M.valid (Submodule.subset_span
  (Finset.mem_union_left D.f.ordinary (D.M.index j).2))).choose

theorem spec (i) : Represents D.f (D.M.scale i) (D.node i) := Classical.choose_spec
  (representatives D.M.valid (Submodule.subset_span (Finset.mem_union_left _ (D.M.index i).2)))

theorem affine_bg (i) :
    ∃ (L : Y D.f →L[ℝ] ℝ) (b : ℝ), ∀ a, D.M.background i a = L (read D.f a).2 + b := by
  apply affine
  unfold Layout.background
  split
  · exact (D.M.eqn _ _).affine
  · exact Submodule.zero_mem _

def bg (i : Fin (D.n+1)) (y : Y D.f) :=
  (D.affine_bg i).choose y + (D.affine_bg i).choose_spec.choose

theorem bg_analytic (i) (y) : AnalyticAt ℝ (D.bg i) y := ((D.affine_bg i).choose.analyticAt y).add analyticAt_const

theorem bg_value (i) (a) : D.bg i (read D.f a).2 = D.M.background i a :=
  ((D.affine_bg i).choose_spec.choose_spec a).symm

variable {i : Fin (D.n+1)}

def index (h : ¬ D.M.dep i) : ↥D.f.free := ⟨D.M.scale i,Finset.mem_sdiff.mpr ⟨(D.M.index i).2,h⟩⟩

theorem free_node (h : ¬ D.M.dep i) : D.node i = freeCoord D.f (D.index h) :=
  D.full.unique (D.spec i).1 (freeCoord _ _).analyticAt (D.spec i).2

theorem dependent (h : D.M.dep i) (z : Space D.f) :
    D.node i z = Real.exp ((∑ j, D.M.coeff i j * D.node j z) + D.bg i z.2) := by
  let u := fun z : Space D.f => Real.exp ((∑ j, D.M.coeff i j * D.node j z) + D.bg i z.2)
  have hu (z) : AnalyticAt ℝ u z :=
    ((Finset.univ.analyticAt_fun_sum fun j _ => analyticAt_const.mul ((D.spec j).1 z)).add
      ((D.bg_analytic i z.2).comp analyticAt_snd)).rexp
  refine congrFun (D.full.unique (D.spec i).1 hu ?_) z
  intro a ha
  have hj (j) := (D.spec j).2 a ha
  simp only [u,hj,bg_value]
  have he := congrFun (D.M.relation h) a
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
  exact (Real.exp_log (ha _ h)).symm.trans (congrArg Real.exp he)

end System
end Hilbert16.Insertion
