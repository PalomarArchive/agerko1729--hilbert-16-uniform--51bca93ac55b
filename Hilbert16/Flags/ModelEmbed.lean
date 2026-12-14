module

public import Hilbert16.Flags.DisplacedAssign
public import Hilbert16.Flags.Native

@[expose] public section

/-! Rebuilding a one-rate model in a larger flag.
The analytic endpoint and optimal truncation law are unchanged.
New levels and logarithmic children are supplied by the larger layout. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.Layout
open Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {g : Frame β} {n q : ℕ}

structure RateMap (L : Layout f l n) (H : Layout g m q) where
  index : Fin (n+1) → Fin (q+1)
  inc : StrictMono index
  dep : ∀ i, L.dep i → H.dep (index i)

variable {L : Layout f l n} {H : Layout g m q}

namespace RateMap
variable (R : L.RateMap H)

def weights (r : Fin (n+1)) (c : Fin (n+1) → ℝ) (j : Fin (q+1)) :=
  ∑ i ∈ Finset.Iio r, if R.index i = j then c i else 0

lemma weights_dep {r : Fin (n+1)} {c : Fin (n+1) → ℝ} {j : Fin (q+1)}
    (h : ∀ i < r, c i ≠ 0 → L.dep i) (hj : R.weights r c j ≠ 0) : H.dep j := by
  by_contra hn
  apply hj
  refine Finset.sum_eq_zero fun i hi => ?_
  split
  · rename_i he
    by_contra hh
    exact hn (he ▸ R.dep _ (h _ (Finset.mem_Iio.mp hi) hh))
  rfl

lemma weights_sum (r : Fin (n+1)) (c : Fin (n+1) → ℝ) (w : Fin (q+1) → ℂ) :
    (∑ j ∈ Finset.Iio (R.index r), (R.weights r c j:ℂ)*w j) =
      ∑ i ∈ Finset.Iio r, (c i:ℂ)*w (R.index i) := by
  simp only [weights,Complex.ofReal_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have he : R.index i ∈ Finset.Iio (R.index r) := Finset.mem_Iio.mpr (R.inc (Finset.mem_Iio.mp hi))
  rw [Finset.sum_eq_single_of_mem (R.index i) he]
  · simp
  exact fun j _ hj => by rw [ite_eq_right hj.symm,Complex.ofReal_zero,zero_mul]

def project {X Y : Type} (p : X → Y) (x : Point q X) : Point n Y := (x.1 ∘ R.index,p x.2)

end RateMap

namespace Model
variable {X Y : Type} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [NormedAddCommGroup X] [NormedSpace ℂ X]
  {bg : Fin (n+1) → Y → ℂ} {bh : Fin (q+1) → X → ℂ} {J : Set Y} {K : Set X}
  (P : L.Model bg J) (R : L.RateMap H) {p : X → Y}
  (hp : AnalyticOnNhd ℂ p K) (hk : MapsTo p K J) (hb : ∀ i, AnalyticOnNhd ℂ (bh i) K)

def embed : H.Model bh K where
  r := R.index P.r
  c := R.weights P.r P.c
  γ := P.γ
  ρ := P.ρ
  pos := P.pos
  rate := P.rate
  dep := R.dep P.r P.dep
  support := fun _ _ hj => R.weights_dep P.support hj
  a := P.a ∘ p
  endpt := P.endpt ∘ Prod.map id p
  g := fun v u m => P.g v u m ∘ p
  E := P.E
  background := hb
  affine _ hu := (P.affine _ (hk hu)).comp (hp _ hu)
  analytic v u h m _ ht := (P.analytic v u h m _ (hk ht)).comp (hp _ ht)
  bound v u h m _ ht := P.bound v u h m _ (hk ht)
  endpoint u Q hq hs := by
    obtain ⟨S,hS,hc,hm⟩ := hs
    obtain ⟨⟨C,hC⟩,ha⟩ := P.endpoint (p ∘ u) Q hq
      ⟨p '' S,image_subset_iff.mpr (hS.trans hk),hc.image_of_continuousOn (hp.continuousOn.mono hS),
        hm.mono fun _ hx => mem_image_of_mem _ hx⟩
    refine ⟨⟨C,?_⟩,ha⟩
    filter_upwards [hC,hm] with t ht hm
    have hu : AnalyticAt ℂ (Prod.map id p) (Q t,u t) :=
      analyticAt_fst.prod ((hp _ (hS hm)).comp_of_eq analyticAt_snd rfl)
    exact ⟨ht.1.comp_of_eq hu rfl,ht.2⟩

lemma embed_action (w : Point q X) : (P.embed R hp hk hb).action w = P.action (R.project p w) := by
  unfold action charge
  change P.ρ*w.1 (R.index P.r) + ((∑ j ∈ Finset.Iio (R.index P.r), (R.weights P.r P.c j:ℂ) * w.1 j) + P.a (p w.2)) = _
  rw [R.weights_sum]
  rfl

lemma embed_value : (P.embed R hp hk hb).value = P.value ∘ R.project p := by
  funext w
  rw [value,P.embed_action]
  rfl

end Model
end Hilbert16.Flags.Layout


