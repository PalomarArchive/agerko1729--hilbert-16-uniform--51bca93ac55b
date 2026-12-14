module

public import Hilbert16.Interior.Secants
public import Hilbert16.Interior.Presented

@[expose] public section

/-! # Polynomial tests on finite analytic graph presentations (§12.34) -/

noncomputable section
open Dulac Set
namespace Hilbert16.Geometry

open Projection

namespace CutGraph

abbrev Point := ℝ × Plane × Plane
abbrev Pair := (Point × Point) × (ℝ × ℝ)

def point (V : Plane → Plane) (σ : ℝ → Plane) (t : ℝ) : Point :=
  (t,σ t,V (σ t))

def matchStep (z : Pair) : ℝ := z.1.2.1 - (z.1.1.1 + z.2.2)
def test (z : Pair) : ℝ := z.2.1*z.2.2^2 - det z.1.1.2.2 (z.1.2.2.1-z.1.1.2.1)^2

theorem analytic_match (z : Pair) : AnalyticAt ℝ matchStep z := by
  exact (analyticAt_fst.comp (analyticAt_snd.comp analyticAt_fst)).sub
    ((analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst)).add (analyticAt_snd.comp analyticAt_snd))

theorem analytic_test (z : Pair) : AnalyticAt ℝ test z := by
  have h : AnalyticAt ℝ (fun w : Pair => w.1.1.2) z :=
    analyticAt_snd.comp (analyticAt_fst.comp analyticAt_fst)
  have h' : AnalyticAt ℝ (fun w : Pair => w.1.2.2) z :=
    analyticAt_snd.comp (analyticAt_snd.comp analyticAt_fst)
  have hu := analyticAt_snd.comp h
  have hv := (analyticAt_fst.comp h').sub (analyticAt_fst.comp h)
  have hd := ((analyticAt_fst.comp hu).mul (analyticAt_snd.comp hv)).sub
    ((analyticAt_snd.comp hu).mul (analyticAt_fst.comp hv))
  exact ((analyticAt_fst.comp analyticAt_snd).mul ((analyticAt_snd.comp analyticAt_snd).fun_pow 2)).sub
    (hd.fun_pow 2)

variable {α : Type} {V : α → Plane → Plane} {σ v : α → ℝ → Plane} {I : α → Set ℝ}

theorem singular (h : Presented (fun a => point (V a) (σ a) '' I a)) :
    Presented (fun a => {t ∈ I a | V a (σ a t) = 0}) := by
  let vel := fun z : Point => z.2.2
  have he : (fun a => {t ∈ I a | V a (σ a t) = 0}) = fun a =>
      Prod.fst '' {z ∈ point (V a) (σ a) '' I a | vel z = 0} := by
    ext a t
    constructor
    · rintro ⟨ht,hv⟩
      exact ⟨_,⟨⟨t,ht,rfl⟩,hv⟩,rfl⟩
    rintro ⟨_,⟨⟨u,hu,rfl⟩,hv⟩,rfl⟩
    exact ⟨hu,hv⟩
  rw [he]
  exact (h.equation vel (fun _ => analyticAt_snd.comp analyticAt_snd)).map _ (fun _ => analyticAt_fst)

theorem secants (h : Presented (fun a => point (V a) (σ a) '' I a)) :
    Presented (fun z : α × (Trial × Trial) =>
      secant (V z.1) (σ z.1) (I z.1) z.2.1 z.2.2) := by
  let A := α × (Trial × Trial)
  let f := fun a : A => point (V a.1) (σ a.1)
  let B := fun a : A => f a '' I a.1
  have hb : Presented B := h.reparam Prod.fst
  let p := fun a : A => (a.2.1.val,a.2.2.val)
  have hp : Presented (fun a => {p a}) := .basic (Basic.parameter
    ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_Icc (a := (0:ℝ)) (b := 1)))
    (fun a => ⟨Ioo_subset_Icc_self a.2.1.property,Ioo_subset_Icc_self a.2.2.property⟩))
  let time := fun z : Pair => z.1.1.1
  have he : (fun z : A => secant (V z.1) (σ z.1) (I z.1) z.2.1 z.2.2) = fun a =>
      time '' {z ∈ {w ∈ (B a ×ˢ B a) ×ˢ {p a} | matchStep w = 0} | 0 < test z} := by
    ext a t
    constructor
    · rintro ⟨ht,ht',hd⟩
      exact ⟨((f a t,f a (t+a.2.2)),p a),
        ⟨⟨⟨⟨mem_image_of_mem _ ht,mem_image_of_mem _ ht'⟩,rfl⟩,sub_self _⟩,sub_pos.mpr hd⟩,rfl⟩
    rintro ⟨⟨⟨x,y⟩,q⟩,⟨⟨⟨⟨⟨u,hu,rfl⟩,⟨w,hw,rfl⟩⟩,rfl⟩,hm⟩,hv⟩,rfl⟩
    have he : w = u + a.2.2 := sub_eq_zero.mp hm
    subst w
    exact ⟨hu,hw,sub_pos.mp hv⟩
  rw [he]
  exact ((((hb.prod hb).prod hp).equation _ analytic_match).positive _ analytic_test).map _
    (fun _ => analyticAt_fst.comp (analyticAt_fst.comp analyticAt_fst))

theorem stratification (h : Presented (fun a => point (V a) (σ a) '' I a))
    (ho : ∀ a, IsOpen (I a)) (hi : ∀ a, (I a).OrdConnected)
    (hd : ∀ a t, t ∈ I a → HasDerivAt (σ a) (v a t) t)
    (hc : ∀ a, ContinuousOn (v a) (I a)) :
    ∃ n, ∀ a, Nonempty (Pieces (V a) (σ a '' I a) (n+(n+1)) (n+1)) :=
  secant_cuts ho hi hd hc (singular h).uniform (secants h).uniform

end CutGraph
end Hilbert16.Geometry
