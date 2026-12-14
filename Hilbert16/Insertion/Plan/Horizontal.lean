module

public import Hilbert16.Insertion.Displacement
public import Hilbert16.Insertion.HorizontalSlope

@[expose] public section

/-! Negligible movements within a fixed free fibre. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags Reexpansion
variable {ι κ : Type*} {l : Filter ι} {k : Filter κ} {L : Floor l}
  {V E V' E' : Type} [NormedAddCommGroup V] [NormedAddCommGroup E]
  [NormedAddCommGroup V'] [NormedAddCommGroup E']
  {x y z : ι → V × E} {r : Filter V} {a : E}

structure Horizontal (L : Floor l) (x y : ι → V × E) : Prop where
  free : ∀ᶠ i in l, (x i).1 = (y i).1
  error : L.Negligible (fun i => x i - y i)

namespace Horizontal

theorem of_eq (he : x =ᶠ[l] y) : Horizontal L x y :=
  ⟨he.mono fun _ h => congrArg Prod.fst h,Floor.negligible_of_zero (he.mono fun _ h => sub_eq_zero.mpr h)⟩

theorem symm (h : Horizontal L x y) : Horizontal L y x :=
  ⟨h.free.mono fun _ e => e.symm,h.error.neg.congr (.of_forall fun _ => neg_sub ..)⟩

theorem trans (h : Horizontal L x y) (j : Horizontal L y z) : Horizontal L x z :=
  ⟨(h.free.and j.free).mono fun _ e => e.1.trans e.2,
    (h.error.add j.error).congr (.of_forall fun _ => sub_add_sub_cancel ..)⟩

theorem pull (h : Horizontal L x y) {τ : κ → ι} (ht : Tendsto τ k l) :
    Horizontal (L.pull ht) (x ∘ τ) (y ∘ τ) :=
  ⟨ht.eventually h.free,h.error.pull ht⟩

theorem goes (h : Horizontal L x y) (hy : Tendsto y l (r ×ˢ 𝓝 a)) :
    Tendsto x l (r ×ˢ 𝓝 a) := by
  have he : Tendsto (fun i => (x i).2 - (y i).2) l (𝓝 0) :=
    by
      have ht : Tendsto (fun i => x i - y i) l (𝓝 0) :=
        squeeze_zero_norm' ((h.error 1).mono fun _ e => e.trans_eq (pow_one _)) L.zero
      exact (continuous_snd.tendsto (0:V × E)).comp ht
  have hs : Tendsto (fun i => (x i).2) l (𝓝 a) := by
    simpa only [sub_add_cancel,zero_add] using he.add hy.snd
  exact (hy.fst.congr' h.symm.free).prodMk hs

variable [NormedSpace ℝ V] [NormedSpace ℝ E] [NormedSpace ℝ E']

theorem move (h : Horizontal L x y) (hy : Tendsto y l (r ×ˢ 𝓝 a))
    {f : V × E → E'} (hf : BoundedSlope (r ×ˢ 𝓝 a) f) :
    L.Negligible (fun i => f (x i) - f (y i)) := by
  obtain ⟨M,_,U,hU,hf⟩ := hf.horizontal
  apply h.error.of_bigO (Asymptotics.IsBigO.of_bound M ?_)
  filter_upwards [(h.goes hy).eventually hU,hy.eventually hU,h.free] with i hi hj he
  exact hf _ hi _ hj he

theorem map [NormedSpace ℝ V'] (h : Horizontal L x y)
    (A : V × E →L[ℝ] V' × E') (ha : ∀ u v, u.1 = v.1 → (A u).1 = (A v).1) :
    Horizontal L (A ∘ x) (A ∘ y) :=
  ⟨h.free.mono fun _ e => ha _ _ e,(h.error.linear A).congr (.of_forall fun _ => A.map_sub ..)⟩

end Horizontal

theorem visible_near {f g : ι → ℝ} (hf : L.Visible f)
    (h : L.Negligible (fun i => g i - f i)) : L.Visible g := by
  apply hf.of_ratio (c:=1) _ one_ne_zero
  have ht := (h.div hf).zero.add_const 1
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [hf.nonzero] with i hi
  rw [sub_div,div_self hi,sub_add_cancel]

end Hilbert16.Insertion
