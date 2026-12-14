module

public import Hilbert16.Insertion.Layout
public import Hilbert16.Elimination.Monomial

@[expose] public section

/-! Moving ordinary targets for arbitrary full layouts. -/

noncomputable section
open Function Set Filter Topology Asymptotics
open scoped Classical
namespace Hilbert16.Insertion.System
open Flags Elimination
variable {α : Type} (D : System α)

theorem nonempty : Nonempty ↥D.f.free := ⟨D.index D.M.zero_free⟩

theorem converges : ∃ b, Tendsto (fun i => (D.F i).2) atTop (𝓝 b) := by
  choose b hb using fun i : ↥D.f.ordinary => D.M.valid.ordinary i.1 i.2
  exact ⟨b,tendsto_pi_nhds.mpr fun j => (hb j).comp tendsto_map⟩

abbrev box : Box :=
  letI := D.nonempty
  let x := fun i => (D.F i).1
  { X := X D.f, Y := Y D.f, free := map x atTop,
    x := x, y := fun i => (D.F i).2, b := D.converges.choose,
    hx := tendsto_map, hy := D.converges.choose_spec }

theorem image (y : D.box.Y) : D.box.free ×ˢ 𝓝 y = map D.box.slice (atTop ×ˢ 𝓝 y) :=
  prod_map_left _ _ _

def background (i : Fin (D.n+1)) (q : ℕ × D.box.Y) := D.bg i q.2

theorem bounded (y : D.box.Y) (i) (_h : D.M.dep i) :
    D.background i =O[atTop ×ˢ 𝓝 y] fun _ => (1:ℝ) :=
  isBigO_const_of_tendsto ((D.bg_analytic i y).continuousAt.tendsto.comp tendsto_snd) one_ne_zero

def ray (y : D.box.Y) : D.M.Ray ((atTop : Filter ℕ) ×ˢ 𝓝 y) :=
  D.M.perturb (tendsto_map.comp tendsto_fst) D.background (D.bounded y)

theorem ray_scales (y : D.box.Y) (j : Fin (D.n+1)) :
    (D.ray y).Z j =ᶠ[atTop ×ˢ 𝓝 y] D.node j ∘ D.box.slice := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hj : D.M.dep j
    · have he : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 y, ∀ k, k < j →
          (D.ray y).Z k p = D.node k (D.box.slice p) := by
        refine eventually_all.mpr fun k => ?_
        by_cases hk : k < j
        · exact (ih k hk).mono fun _ h _ => h
        exact Eventually.of_forall fun _ h => (hk h).elim
      filter_upwards [he] with p hp
      have hf := congrFun ((D.ray y).eq_dep hj) p
      simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hf
      change Real.exp ((D.ray y).F j p) = D.node j (D.box.slice p)
      rw [hf,D.dependent hj]
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : D.M.coeff j k = 0
      · simp [hk]
      rw [hp k ((D.M.coeff_le_child hk).trans_lt (D.M.child_lt hj))]
    rw [D.free_node hj]
    exact D.M.perturb_free (tendsto_map.comp tendsto_fst) D.background (D.bounded y) hj

def W : Scales D.box (D.n+1) where
  Z := fun i => D.node i.rev
  grows := by
    intro y i
    rw [D.image,tendsto_map'_iff]
    exact ((D.ray y).Z_grows _).congr' (D.ray_scales _ _)
  separated := by
    intro y i j h
    have he := ((D.ray y).Z_separated (Fin.rev_lt_rev.mpr h)).congr' (D.ray_scales _ _) (D.ray_scales _ _)
    rw [D.image]
    exact IsLittleO.of_bound fun _ hc => he.bound hc

abbrev chart : Chart := ⟨D.box,D.n+1,D.W⟩

variable {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Flagged a)

theorem start_box : (start C).box = C.box := rfl

theorem start_node (j) : (start C).node j = C.scales j :=
  funext fun q => by
    have h := ((start C).spec j).2 (C.back q) (C.back_mem q)
    change (start C).node j (C.coords (C.back q)) = _ at h
    exact (congrArg ((start C).node j) (C.coords_back q).symm).trans h

end Hilbert16.Insertion.System
