module

public import Hilbert16.Reexpansion.Pending

@[expose] public section

/-! Elementary stages with a pending width. -/

noncomputable section
open Filter Function Topology
namespace Hilbert16.Reexpansion.External.Pending
open Elimination Box
variable {B D : Box} {L : HitFloor} {F G M : B.Scalar} {k : ℕ}

def extend (R : B.Change D) (T : Pending D (F ∘ R.map) (L.pull R.inc.tendsto_atTop) k) :
    Pending B F L k where
  toPlan := T.toPlan.extend R
  test := T.test
  terminal := T.terminal
  power := T.power
  negligible := T.negligible
  estimate := T.estimate

def factor {c : ℝ} (T : Pending B G L k)
    (he : ∀ᶠ t in B.slices, F (B.slice t) = M (B.slice t) * G (B.slice t))
    (hm : Tendsto (M ∘ B.slice) B.slices (𝓝 c)) : Pending B F L k where
  toPlan := T.toPlan
  test := T.test
  terminal := T.terminal
  power := T.power
  negligible := T.negligible
  estimate := by
    intro ι l q w hq h
    have hi := T.toPlan.toSlice hq w.zero
    have ht := (hm.comp hi).mul (T.estimate q w hq h)
    rw [mul_zero] at ht
    refine ht.congr' ?_
    filter_upwards [T.toPlan.onSlice hq w.zero,hi.eventually he] with i hs he
    dsimp only [comp_apply]
    rw [hs,he,mul_div_assoc]

def identity (k : ℕ) (h : B.Identical F) (hs : Spreads B F) : Pending B F L k where
  toPlan := Plan.same B L
  test := 0
  terminal := Or.inl rfl
  power := 0
  negligible := Floor.negligible_of_zero (Eventually.of_forall fun _ => rfl)
  estimate := by
    intro ι l q w hq _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hq.eventually hs,(tendsto_fst.comp hq).eventually h] with i hs he
    change 0 = F (B.slice (q i)) / _
    rw [hs he,zero_div]

variable {C : Chart} {f : C.Scalar}

def small (H : C.W.First f) (h : L.Negligible (C.values (C.W.monomial H.order))) (k : ℕ) :
    Pending C.box f L k where
  toPlan := Plan.same C.box L
  test := C.W.monomial H.order
  terminal := Or.inr ⟨C,H.order,ContinuousLinearMap.id ℝ _,rfl,fun _ => rfl⟩
  power := k
  negligible := h
  estimate := by
    intro ι l q w hq he
    have ht := he.mul (H.limit.self_of_nhds.comp ((C.box.slice_limit _).comp hq))
    rw [zero_mul] at ht
    refine ht.congr' (Eventually.of_forall fun i => ?_)
    change C.W.monomial H.order (C.box.slice (q i)) / w.r i^k *
      (f (C.box.slice (q i)) / C.W.monomial H.order (C.box.slice (q i))) = f (C.box.slice (q i)) / w.r i^k
    rw [div_mul_eq_mul_div,mul_div_cancel₀ _ (C.W.pos _ _).ne']

theorem divide {a : Flags.Exponent C.n} (h : 0 ≤ a) (T : Pending C.box (C.W.normalize a f) L k) :
    Nonempty (Pending C.box f L k) := by
  rcases h.eq_or_lt with he | hp
  · rw [← he,Scales.normalize_zero] at T
    exact ⟨T⟩
  exact ⟨T.factor (Eventually.of_forall fun q => (mul_div_cancel₀ _ (C.W.pos _ _).ne').symm)
    ((C.W.small hp C.box.b).comp (C.box.slice_limit C.box.b))⟩

end Hilbert16.Reexpansion.External.Pending
