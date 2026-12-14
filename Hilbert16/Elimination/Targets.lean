module

public import Hilbert16.Elimination.Global
public import Hilbert16.Flags.Stability

@[expose] public section

/-!
# Varying ordinary inputs with all free scales fixed

Back substitution on the full product chart gives exactly the
values from the triangular perturbation in Lemma 4.7.
-/

noncomputable section
open Function Set Filter Asymptotics Topology
open scoped Classical
namespace Hilbert16.Elimination.Flagged
open Flags
variable {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Flagged a)
  {j : Fin (C.n+1)} {f : (ι → ℝ) → ℝ}

theorem affine (h : f ∈ Submodule.span ℝ (insert 1 (↑C.frame.ordinary : Set ((ι → ℝ) → ℝ)))) :
    ∃ L : C.box.Y →L[ℝ] ℝ, ∃ b : ℝ, ∀ q, f (C.back q) = L q.2 + b := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    rcases hx with rfl | hx
    · exact ⟨0,1,fun _ => by simp⟩
    let i : ↥C.frame.ordinary := ⟨x,hx⟩
    refine ⟨ContinuousLinearMap.proj i,0,fun q => ?_⟩
    rw [add_zero]
    exact congrFun (congrArg Prod.snd (C.coords_back q)) i
  | zero => exact ⟨0,0,fun _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨L,b,hL⟩ := hx
    obtain ⟨M,c,hM⟩ := hy
    exact ⟨L+M,b+c,fun q => by simp only [Pi.add_apply,hL,hM,add_apply]; ring⟩
  | smul c x _ hx =>
    obtain ⟨L,b,hL⟩ := hx
    exact ⟨c • L,c*b,fun q => by simp only [Pi.smul_apply,hL,smul_apply,smul_eq_mul,mul_add]⟩

def scales (j : Fin (C.n+1)) : C.box.Scalar := C.layout.scale j ∘ C.back

theorem scales_free (h : ¬ C.layout.dep j) (q : C.box.X × C.box.Y) :
    C.scales j q = q.1 ⟨C.layout.scale j,Finset.mem_sdiff.mpr ⟨(C.layout.index j).2,h⟩⟩ :=
  congrFun (congrArg Prod.fst (C.coords_back q)) ⟨_,Finset.mem_sdiff.mpr ⟨(C.layout.index j).2,h⟩⟩

theorem scales_dep (h : C.layout.dep j) (q : C.box.X × C.box.Y) :
    C.scales j q = Real.exp ((∑ k, C.layout.coeff j k * C.scales k q) + C.layout.background j (C.back q)) := by
  have he := congrFun (C.layout.relation h) (C.back q)
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at he
  exact (Real.exp_log (C.back_mem q _ h)).symm.trans (congrArg Real.exp he)

def input : ℕ × C.box.Y → C.box.X × C.box.Y := Prod.map C.box.x id

theorem input_filter (y : C.box.Y) : C.box.free ×ˢ 𝓝 y = map C.input (atTop ×ˢ 𝓝 y) :=
  prod_map_left _ _ _

def bg (i : Fin (C.n+1)) := C.layout.background i ∘ C.back ∘ C.input

theorem bg_bounded (y : C.box.Y) (i : Fin (C.n+1)) (h : C.layout.dep i) :
    C.bg i =O[atTop ×ˢ 𝓝 y] fun _ => (1:ℝ) := by
  have hh : C.layout.background i ∈ Submodule.span ℝ (insert 1 (↑C.frame.ordinary : Set _)) := by
    rw [Layout.background,dite_eq_left h]
    exact (C.layout.eqn _ h).affine
  obtain ⟨A,b,hA⟩ := C.affine hh
  have he : C.bg i = fun p => A p.2 + b := funext fun p => hA _
  rw [he]
  exact isBigO_const_of_tendsto (((A.continuous.tendsto y).comp tendsto_snd).add_const b) one_ne_zero

def ray (y : C.box.Y) : C.layout.Ray ((atTop : Filter ℕ) ×ˢ 𝓝 y) :=
  C.layout.perturb (tendsto_map.comp tendsto_fst) C.bg (C.bg_bounded y)

theorem ray_scales (y : C.box.Y) (j : Fin (C.n+1)) :
    (C.ray y).Z j =ᶠ[atTop ×ˢ 𝓝 y] C.scales j ∘ C.input := by
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hj : C.layout.dep j
    · have he : ∀ᶠ p in (atTop : Filter ℕ) ×ˢ 𝓝 y, ∀ k, k < j →
          (C.ray y).Z k p = C.scales k (C.input p) := by
        refine eventually_all.mpr fun k => ?_
        by_cases hk : k < j
        · exact (ih k hk).mono fun _ h _ => h
        exact Eventually.of_forall fun _ h => (hk h).elim
      filter_upwards [he] with p hp
      have hf := congrFun ((C.ray y).eq_dep hj) p
      simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hf
      change Real.exp ((C.ray y).F j p) = C.scales j (C.input p)
      rw [hf,C.scales_dep hj]
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : C.layout.coeff j k = 0
      · simp [hk]
      rw [hp k ((C.layout.coeff_le_child hk).trans_lt (C.layout.child_lt hj))]
    have he := C.layout.perturb_free (tendsto_map.comp tendsto_fst) C.bg (C.bg_bounded y) hj
    filter_upwards [he] with p hp
    change (C.ray y).Z j p = C.scales j (C.input p)
    rw [C.scales_free hj]
    exact hp

theorem scales_grow (y : C.box.Y) (j : Fin (C.n+1)) :
    Tendsto (C.scales j) (C.box.free ×ˢ 𝓝 y) atTop := by
  rw [C.input_filter,tendsto_map'_iff]
  exact ((C.ray y).Z_grows j).congr' (C.ray_scales y j)

theorem scales_ordered (y : C.box.Y) {i : Fin (C.n+1)} (h : i < j) :
    C.scales i =o[C.box.free ×ˢ 𝓝 y] C.scales j := by
  have he := ((C.ray y).Z_separated h).congr' (C.ray_scales y i) (C.ray_scales y j)
  rw [C.input_filter]
  exact IsLittleO.of_bound fun _ hc => he.bound hc

end Hilbert16.Elimination.Flagged
