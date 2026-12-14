module

public import Hilbert16.Flags.ChangeFilter
public import Hilbert16.Realization.Moving.Ordinary

@[expose] public section

/-!
# Tests through neighboring free inputs

Reset the ordinary coordinates to those of the anchor before
constructing the flag. Restore the requested ordinary point by
constant backgrounds on the test. This keeps free inputs variable
in a whole neighborhood of each sufficiently late sample.
-/

noncomputable section
open Function Filter Asymptotics Set Topology
namespace Hilbert16.Elimination.Flagged
open Flags Layout

variable {ι : Type} [Fintype ι] {a : ℕ → ι → ℝ} (C : Flagged a)
  {y : C.box.Y} {M A U p : ℝ}

abbrev Site := ℕ × C.box.X × C.box.Y

def around (y : C.box.Y) : Filter C.Site :=
  (C.sample y).bind fun x => map (fun v => (x.1,v)) (𝓝 (C.input x))

def reset (x : C.Site) := C.back (x.2.1,C.box.y x.1)

def ordinaryAt (x : C.Site) := (x.1,x.2.2)

lemma map_site (y : C.box.Y) : map Prod.snd (C.around y) = (C.box.free ×ˢ 𝓝 y).bind 𝓝 := by
  rw [C.input_filter]
  ext s
  change (∀ᶠ x in C.around y, x.2 ∈ s) ↔ ∀ᶠ x in (map C.input (C.sample y)).bind 𝓝, x ∈ s
  rw [around,eventually_bind,eventually_bind]
  rfl

lemma ordinaryAround (y : C.box.Y) : Tendsto C.ordinaryAt (C.around y) (C.sample y) := by
  have h₁ : Tendsto (fun x : C.Site => x.1) (C.around y) atTop := by
    intro s hs
    change ∀ᶠ x in C.around y, x.1 ∈ s
    refine eventually_bind.mpr ?_
    filter_upwards [tendsto_fst.eventually hs] with x hx
    change ∀ᶠ v in 𝓝 (C.input x), x.1 ∈ s
    exact Eventually.of_forall (fun _ => hx)
  have h₂ : Tendsto (fun x : C.Site => x.2.2) (C.around y) (𝓝 y) := by
    intro s hs
    change ∀ᶠ x in C.around y, x.2.2 ∈ s
    obtain ⟨V,hv,ho,hy⟩ := mem_nhds_iff.mp hs
    refine eventually_bind.mpr ?_
    filter_upwards [tendsto_snd.eventually (ho.mem_nhds hy)] with x hx
    change ∀ᶠ v in 𝓝 (C.input x), v.2 ∈ s
    exact continuousAt_snd (mem_of_superset (ho.mem_nhds hx) hv)
  exact h₁.prodMk h₂

theorem reset_nearby {m : Filter C.Site} (hm : m ≤ C.around y) :
    Nearby C.frame (map (a ∘ C.σ) atTop) (map C.reset m) := by
  refine ⟨?_,fun _ hz => ?_⟩
  · intro s hs
    change ∀ᶠ x in m, C.reset x ∈ s
    refine hm (eventually_bind.mpr ?_)
    have he : ∀ᶠ i in atTop, s ∈ 𝓝 (a (C.σ i)) := eventually_bind.mp hs
    filter_upwards [tendsto_fst.eventually (C.domain.and he)] with x hx
    change ∀ᶠ v in 𝓝 (C.input x), C.back (v.1,C.box.y x.1) ∈ s
    have ht : ContinuousAt (fun v : C.box.X × C.box.Y => C.back (v.1,C.box.y x.1)) (C.input x) :=
      (C.analytic_back _).continuousAt.comp (continuousAt_fst.prodMk continuousAt_const)
    have he : C.back ((C.input x).1,C.box.y x.1) = a (C.σ x.1) := C.back_coords hx.1
    exact ht (show s ∈ 𝓝 (C.back ((C.input x).1,C.box.y x.1)) by rw [he]; exact hx.2)
  exact C.domain.mono fun _ hx => (C.reached.nodes_analytic C.initial hx _ hz).continuousAt

lemma bg_ordinaryAt (x : C.Site) {i : Fin (C.n+1)} (hi : C.layout.dep i) :
    C.bg i (C.ordinaryAt x) = C.layout.background i (C.back x.2) := by
  obtain ⟨A,b,h⟩ := C.affine (C.layout.eqn _ hi).affine
  unfold bg
  rw [Layout.background,dite_eq_left hi]
  exact (h _).trans (h x.2).symm

variable {m : Ultrafilter C.Site}

def resetLayout (hm : (m : Filter C.Site) ≤ C.around y) :
    Layout C.frame (map C.reset m) C.n :=
  (C.reset_nearby hm).layout C.layout (C.frame.decided_ultra (m.map C.reset))

lemma reset_rule (hm : (m : Filter C.Site) ≤ C.around y) : (C.resetLayout hm).SameRule C.layout :=
  ⟨rfl,rfl,rfl⟩

def resetRay (hm : (m : Filter C.Site) ≤ C.around y) : (C.resetLayout hm).Ray (m : Filter C.Site) :=
  (C.resetLayout hm).perturb tendsto_map (fun i => C.bg i ∘ C.ordinaryAt)
    (fun i hi => (C.bg_bounded y i hi).comp_tendsto ((C.ordinaryAround y).mono_left hm))

theorem reset_scales (hm : (m : Filter C.Site) ≤ C.around y) (j : Fin (C.n+1)) :
    (C.resetRay hm).Z j =ᶠ[(m : Filter C.Site)] C.scales j ∘ Prod.snd := by
  let G := C.resetLayout hm
  let R := C.resetRay hm
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    by_cases hj : C.layout.dep j
    · have he : ∀ᶠ x in (m : Filter C.Site), ∀ k, k < j → R.Z k x = C.scales k x.2 := by
        refine eventually_all.mpr fun k => ?_
        by_cases hk : k < j
        · exact (ih k hk).mono fun _ h _ => h
        exact Eventually.of_forall fun _ h => (hk h).elim
      filter_upwards [he] with x hx
      have h := congrFun (R.eq_dep hj) x
      simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
      change R.F j x = (∑ k, C.layout.coeff j k * R.Z k x) + C.bg j (C.ordinaryAt x) at h
      change Real.exp (R.F j x) = C.scales j x.2
      rw [h,C.bg_ordinaryAt x hj,C.scales_dep hj]
      congr 2
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : C.layout.coeff j k = 0
      · simp [hk]
      rw [hx k ((C.layout.coeff_le_child hk).trans_lt (C.layout.child_lt hj))]
    have he : R.Z j =ᶠ[(m : Filter C.Site)] G.scale j ∘ C.reset :=
      G.perturb_free tendsto_map (fun i => C.bg i ∘ C.ordinaryAt)
        (fun i hi => (C.bg_bounded y _ hi).comp_tendsto ((C.ordinaryAround y).mono_left hm)) hj
    filter_upwards [he] with x hx
    change R.Z j x = C.scales j (x.2.1,C.box.y x.1) at hx
    change R.Z j x = C.scales j x.2
    rw [hx,C.scales_free hj,C.scales_free hj]

theorem near_tests (hm : (m : Filter C.Site) ≤ C.around y) (H : C.layout.Fixed M) (hA : M ≤ A)
    (hp : p ∈ Icc 2 U) :
    ∃ T : C.layout.Moving (m : Filter C.Site) A 1 U p, (∀ x, T.stage 0 x ≤ 0) ∧
      (∀ᶠ x in (m : Filter C.Site), T.b x = (C.ray y).test (C.ordinaryAt x)) ∧
      ∀ᶠ x in (m : Filter C.Site), ∀ i, (T.D x).scale i 0 = C.weights.Z i.rev x.2 := by
  let h := C.reset_rule hm
  obtain ⟨Y,hY⟩ := C.ordinary_holo y 1
  have hh : ∀ᶠ x in (m : Filter C.Site), (C.resetLayout hm).Holo (1+1) Y ((C.resetRay hm).test x) := by
    filter_upwards [((C.ordinaryAround y).mono_left hm).eventually hY] with x hx
    exact ⟨hx.analytic,hx.symmetric,hx.bounded,hx.rate⟩
  obtain ⟨T,_,hd,hT⟩ := (h.symm.fixed H).moving hA hp (C.resetRay hm)
    (fun _ => show -(1:ℝ) < 0 by norm_num) tendsto_map hh
  refine ⟨h.moving T,?_,hT.mono (fun _ hx => hx.2),?_⟩
  · intro x
    change T.d x + 10*(0:ℕ) ≤ 0
    rw [hd]
    change (0:ℝ) + 10*(0:ℕ) ≤ 0
    norm_num
  filter_upwards [hT,eventually_all.mpr (C.reset_scales hm)] with x hx he i
  change Real.exp (C.layout.realPath (T.a x) (T.b x) i 0) = C.scales i.rev.rev x.2
  rw [← h.realPath,hx.1,hx.2,Fin.rev_rev]
  exact he i

end Hilbert16.Elimination.Flagged
