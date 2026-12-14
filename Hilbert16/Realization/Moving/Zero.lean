module

public import Hilbert16.Realization.Moving.Ordinary
public import Hilbert16.Realization.Root

@[expose] public section

/-! Formally zero roots along the ordinary paths. The zero case
uses only individual expansions and real analytic continuation.
It does not require a uniform finite leading budget. -/

noncomputable section

namespace Hilbert16.Flags.Layout.TestPath

open Set Filter Topology Gluing

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}

variable {Y : Type} [Zero Y] {R : Bands Y}

def ZeroRoot (R : Bands Y) (v : ℝ) : Prop :=
  D.Expands R ∧ R.admissible [] ∧ (∀ w, R.array w = 0) ∧
    (∀ᶠ z in far (D.zone (Fin.last n)), AnalyticAt ℂ (R.band []) z) ∧
    D.Growth (Fin.last n) (D.zone (Fin.last n)) (R.band []) ∧
    AnalyticOnNhd ℝ (fun x : ℝ => R.band [] x) (Ici 0) ∧ R.band [] 0 = v

variable {D}

theorem ZeroRoot.value [Driven drift] {v : ℝ} (h : D.ZeroRoot R v) : v = 0 := by
  obtain ⟨h,hv,hz,hh,hg,hr,ht⟩ := h
  obtain ⟨S,X,hS,hhol,hq,hp,hu,hX,hfront,hin⟩ := D.root_setting_drift hh hg
  let H := D.root R hv (Regular.of_hol hh hg)
  have hi : (D.chart R).ZeroAt H := hz
  have he := (D.chart R).root_zero h.allOrders hi S hhol hq hp
    (hu.mono fun _ hu => ⟨congrFun hS _,hu.2.trans (add_le_add_right ((D.band _).δ_small.trans (by norm_num)) _)⟩) hX hfront hin
  have hz : ∀ᶠ u : ℝ in atTop, R.band [] u = 0 := hu.mono fun _ hu => (congrFun hS _).symm.trans (he hu.1)
  have h₀ := Continuation.zero_on_interval isPreconnected_Ici (eventually_ge_atTop 0) hr hz (mem_Ici.mpr le_rfl)
  exact Complex.ofReal_eq_zero.mp (ht.symm.trans h₀)

end Hilbert16.Flags.Layout.TestPath

namespace Hilbert16.Elimination.Flagged

open Flags Layout Set Filter Topology

variable {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Flagged a) {g : C.box.Scalar} {y : C.box.Y}

def ZeroArray (g : C.box.Scalar) (y : C.box.Y) : Prop :=
  ∀ᶠ x in C.sample y, ∃ (A B U p : ℝ) (Y : Type) (_ : Zero Y) (R : TestPath.Bands Y)
    (D : C.layout.TestPath ((C.ray y).anchor x) ((C.ray y).test x) A B U p), D.ZeroRoot R (g (C.input x))

variable {C}

lemma ZeroArray.identical (h : C.ZeroArray g y) : g =ᶠ[C.box.free ×ˢ 𝓝 y] 0 := by
  rw [C.input_filter]
  change ∀ᶠ x in C.sample y, g (C.input x) = 0
  filter_upwards [h] with x h
  obtain ⟨A,B,U,p,Y,hY,R,D,h⟩ := h
  let _ := hY
  exact h.value

theorem small_of_zero (h : ∀ᶠ y in 𝓝 C.box.b, C.ZeroArray g y) : C.box.Small g :=
  h.mono fun _ hy => tendsto_const_nhds.congr' hy.identical.symm

theorem resolved_of_bands
    (h : (∀ᶠ y in 𝓝 C.box.b, C.ZeroArray g y) ∨
      ∃ (v : Exponent (C.n+1)) (f : C.box.Y → ℝ) (f' : C.box.Y → ℂ),
        AnalyticAt ℝ f C.box.b ∧ ¬ f =ᶠ[𝓝 C.box.b] 0 ∧
        ∀ᶠ y in 𝓝 C.box.b, C.HasLeaf g v y (f y) (f' y)) : C.box.Resolved g := by
  rcases h with h | ⟨_,_,_,ha,hn,h⟩
  · exact .inl (small_of_zero h)
  · exact .inr (leading_of_leaf ha hn h).2

end Hilbert16.Elimination.Flagged
