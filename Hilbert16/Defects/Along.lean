module

public import Hilbert16.Defects.Strip

@[expose] public section

/-! Simultaneous quantitative bounds on a forward ray with a bounded
holomorphic test. Uniformity includes the whole real interval. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Filter Function Set Topology Defects

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  (L : Layout f l n) (a : α) (b : Fin (n+1) → ℂ → ℂ) {i j k r : Fin (n+1)}
  {M A B C U ε : ℝ} {N : ℕ}

abbrev reScale (i : Fin (n+1)) (z : ℂ) := (Complex.exp (L.path a b i z)).re
abbrev cosine (i : Fin (n+1)) (z : ℂ) := Real.cos (L.path a b i z).im
abbrev gapAt (i : Fin (n+1)) (u : ℝ) := L.realPath a b i u - L.realPath a b (prev i) u
abbrev speedAt (i : Fin (n+1)) (u : ℝ) := L.rate a b i u - L.rate a b (prev i) u

def FirstSector (B C : ℝ) (i : Fin (n+1)) (z : ℂ) : Prop :=
  -B ≤ z.re ∧ |z.im| * L.rate a b i z.re ≤ C ∧ |(L.path a b i z).im| ≤ Real.pi/2

/-- The real and strip estimates used in the comparisons. The quantitative
threshold T is reserved for the two scales of the adjacent pair. -/
structure Along (M A B C U ε : ℝ) (N : ℕ) (i : Fin (n+1)) (T : ℝ) : Prop where
  track : Track (Ici (-B)) M (L.realPath a b) i
  floor : ∀ u, -B ≤ u → Real.exp u ≤ L.realPath a b (prev i) u
  large : ∀ u, -B ≤ u → T ≤ L.realPath a b (prev i) u ∧ T ≤ L.gapAt a b i u
  dep : ∀ r, L.dep r → ∀ u, -B ≤ u →
    L.realPath a b r u ≤ M * Real.exp (L.realPath a b (L.child r) u) ∧
    Real.exp (L.realPath a b (L.child r) u) ≤ M * L.realPath a b r u
  strip : ∀ j z, L.FirstSector a b B C j z → L.Strip M U ε N j z.im
    (fun k => L.realPath a b k z.re) (fun k => L.rate a b k z.re)
    (fun k => L.path a b k z) (fun k p => (L.sideFn a b k A p z).re)

variable {L a b} {T Y : ℝ} (H : L.Fixed M)

include H in
theorem Fixed.along [l.NeBot] (hi : i ≠ 0) (hA : M ≤ A) (hN : U+1 < (N : ℝ)) (he : 0 < ε) :
    ∀ᶠ a in l, ∀ b, L.Holo B Y b → L.Along a b M A B C U ε N i T := by
  let R := L.forward B Y
  have hd : ∀ᶠ p in L.packets B Y, ∀ r, L.dep r →
      R.F r p ≤ M * R.Z (L.child r) p ∧ R.Z (L.child r) p ≤ M * R.F r p := by
    refine eventually_all.mpr fun r => ?_
    by_cases hr : L.dep r
    · exact (H.real_bounds hr).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (hr h).elim
  have hg := ((R.grows (prev i)).1.eventually_ge_atTop T).and
    (((R.grows i).2.1 _ (prev_lt hi)).eventually_ge_atTop T)
  have hs := eventually_all.mpr (H.forward_strip (B := B) (Y := Y) (C := C) hA hN he)
  filter_upwards [L.forward_rates B Y, L.forward_adjacent_eight B Y hi, L.packets_iff.mp hd,
    L.packets_iff.mp hg, (L.grows_anchorLog 0).eventually_ge_atTop 1,hs]
    with a ha hb hd hg hf hs b hh
  have h (j) (u) (hu : -B ≤ u) := (ha b hh u hu j).1
  have h' (j k) (hjk : k < j) (u) (hu : -B ≤ u) := (ha b hh u hu j).2 _ hjk
  have E : Track (Ici (-B)) M (L.realPath a b) i := by
    refine ⟨convex_Ici _,hi,by linarith [H.large],h,h',fun u hu => ?_⟩
    refine (hb b hh _ hu).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right H.large ?_) ?_)
    · have hp := (h' _ _ (prev_lt hi) u hu).large
      exact le_trans (by norm_num) hp
    · linarith [(h (prev i) u hu).large,(h (prev i) u hu).lower]
  refine ⟨E,?_,hg b hh,fun r hr u hu => hd b hh u hu r hr,?_⟩
  · intro u hu
    refine le_trans ?_ (E.le (Fin.zero_le _) hu)
    rw [L.realPath_rule _ (hh.real (real_mem_window hu))]
    simp only [realRule,L.zero_free,↓reduceIte, slow]
    exact le_mul_of_one_le_left (Real.exp_pos _).le hf
  intro j z hz
  have hp := (E.log j).speed_pos hz.1
  have hsector : |L.phase a b j z.re z.im| ≤ Real.pi/2 := by simpa only [phase,point_re_im] using hz.2.2
  have h₁ := hs j b hh _ hz.1 _ ((le_div_iff₀ hp).mpr hz.2.1) hsector
  simpa only [sideRe,point_re_im] using h₁

namespace Along

variable (D : L.Along a b M A B C U ε N i T) {z : ℂ}
include D

lemma nest (hk : k ≤ j) (hz : L.FirstSector a b B C j z) : L.FirstSector a b B C k z := by
  rcases hk.eq_or_lt with rfl | h
  · exact hz
  have hp := sub_nonneg.mp (D.track.sub_rate h.le hz.1).1
  exact ⟨hz.1,(mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans hz.2.1,
    ((D.strip j z hz).phases k h).le.trans hz.2.2⟩

lemma smaller (hk : k < j) (hz : L.FirstSector a b B C j z) {p : ℝ} (hp : p ∈ Icc 2 U) :
    0 < L.reScale a b k z ∧ L.reScale a b k z / 2 ≤ (L.sideFn a b k A p z).re := by
  have hc := (D.strip j z hz).nest k hk
  have hh := D.strip k z (D.nest hk.le hz)
  have hη := pos_of_mul_pos_right ((zero_lt_one.trans_le (le_max_left _ _)).trans_le hc)
    ((D.track.log k).speed_pos hz.1).le
  exact ⟨(mul_pos (half_pos (Real.exp_pos _)) hη).trans_le hh.amplitude.1,
    hh.lower p hp ((le_max_right _ _).trans hc)⟩

lemma current (hj : prev i ≤ j) (hz : L.FirstSector a b B C j z) {p : ℝ}
    (hp : p ∈ Icc 2 U) (hs : j = prev i → 0 ≤ (L.sideFn a b j A p z).re) :
    1 ≤ 2 * L.cosine a b (prev i) z * L.realPath a b (prev i) z.re ^ N := by
  apply (D.strip _ _ (D.nest hj hz)).poly p hp
  rcases hj.eq_or_lt with rfl | h
  · exact hs rfl
  have hh := D.smaller h hz hp
  exact (half_pos hh.1).le.trans hh.2

end Along
end Hilbert16.Flags.Layout

