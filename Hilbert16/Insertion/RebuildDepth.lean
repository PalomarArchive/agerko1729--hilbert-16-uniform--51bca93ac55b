module

public import Hilbert16.Insertion.RebuiltDivisor
public import Hilbert16.Insertion.SignedRebuild
public import Hilbert16.Insertion.Lower

@[expose] public section

/-! One Taylor depth works on all charts for which the same
power bounds the divisor from below. -/

noncomputable section
open Function Filter Set Topology
namespace Hilbert16.Insertion
open Elimination Box Flags
variable {B : Box} {A : B.Axis} {F : B.Scalar} {m : ℕ} (C : A.Contacts F m)
open Reexpansion
variable {ι : Type*} {l : Filter ι} (L : Floor l) {x : ι → B.X × B.Y} (hx : Tendsto x l B.ranges)
  {M : ℝ} (hw : ∀ᶠ i in l, |pivot C (x i)| ≤ M * L.r i)
  (hc : Core B.ranges (pivot C))
include hx hw hc

theorem rebuild_bound {f : B.Scalar} (hf : Core B.ranges f) {k n : ℕ} (hn : k < n) :
    ∀ᶠ i in l, |f (freeze C (x i)) - rebuild C f n (x i)| ≤ L.r i ^ k := by
  have h := (rebuild_error C L hc hf hx hw n 0).value
  filter_upwards [h k (by simpa using hn),weight L k] with i hi he
  exact hi.trans_eq he

theorem rebuild_relative {f : B.Scalar} (hf : Core B.ranges f) {q n : ℕ} (hn : q+1 < n)
    {d : ι → ℝ} {c : ℝ} (hp : 0 < c) (hd : ∀ᶠ i in l, c * L.r i^q ≤ |d i|) :
    Tendsto (fun i => (f (freeze C (x i)) - rebuild C f n (x i)) / d i) l (𝓝 0) := by
  have ht : Tendsto (fun i => L.r i / c) l (𝓝 0) := by simpa only [zero_div] using L.zero.div_const c
  apply squeeze_zero_norm' _ ht
  filter_upwards [rebuild_bound C L hx hw hc hf hn,hd,L.pos] with i hi hu hv
  rw [Real.norm_eq_abs,abs_div]
  calc
    _ ≤ L.r i^(q+1) / (c * L.r i^q) := div_le_div₀ (by positivity) hi (by positivity) hu
    _ = _ := by rw [pow_succ]; field_simp

variable {α : Type} {E : System α} {G : StateGraph E B} {a : Exponent (E.n+1)}

theorem rebuild_monomial (hg : G.Tame) (ha : 0 < a) (hf : Core B.ranges (G.W.monomial a))
    {q n : ℕ} (hn : q+1 < n) {c : ℝ} (hp : 0 < c)
    (hd : ∀ᶠ i in l, c * L.r i^q ≤ G.W.monomial a (x i)) :
    Tendsto (fun i => rebuild C (G.W.monomial a) n (x i) / G.W.monomial a (x i)) l (𝓝 1) := by
  have he : ∀ᶠ i in l, c * L.r i^q ≤ |G.W.monomial a (x i)| := hd.mono fun _ hi => hi.trans (le_abs_self _)
  have ht := active_divisor C L hc hg ha hx hw (Or.inr ⟨q,c,hp,he⟩)
  have hk := rebuild_relative C L hx hw hc hf hn hp he
  simpa only [sub_zero,sub_div,sub_sub_cancel] using ht.sub hk

end Hilbert16.Insertion
