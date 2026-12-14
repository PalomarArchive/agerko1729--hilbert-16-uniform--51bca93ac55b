module

public import Hilbert16.Flags.Journey.Strip
public import Hilbert16.Flags.Journey.Band
public import Hilbert16.Realization.Test

@[expose] public section

/-! Tests on delayed rays of prepared anchors. -/

noncomputable section
open Function Filter Set Topology Asymptotics Complex
open scoped ComplexConjugate
namespace Hilbert16.Flags.Layout.Horizon
variable {α β γ : Type*} {l : Filter α} [l.NeBot] {s₀ : Filter β} {q : Filter γ}
  {f : Frame α} {n : ℕ} {L : Layout f l n} (E : L.Horizon s₀) {i j r : Fin (n+1)}
  {M A : ℝ} {N : ℕ}

lemma forward_deriv (Y : ℝ) (i : Fin (n+1)) :
    ∀ᶠ x in s₀, let a := E.a x; let B := E.B x; ∀ b, L.Holo B Y b → ∀ z ∈ L.angularStrip a b i B 2,
      ‖deriv (L.path a b i) z‖ ≤ 2 * L.rate a b i z.re := by
  obtain ⟨_,_,he⟩ := E.forward_estimate Y 2 1 (show i ≤ i from le_rfl)
  filter_upwards [he 1 one_pos] with x h a B b hb z hz
  have ht := h b hb z hz
  have hd : 0 ≤ L.rate a b i z.re := by linarith [ht.speed,ht.large]
  have hh := norm_sub_norm_le (deriv (L.path a b i) z) (L.rate a b i z.re : ℂ)
  rw [Complex.norm_real,Real.norm_of_nonneg hd] at hh
  linarith [ht.derivative]

theorem testPath_common (H : L.Fixed M) (ha : M ≤ A) (U Y : ℝ) (hN : U+1 < (N:ℝ)) :
    ∀ᶠ x in s₀, let a := E.a x; let B := E.B x; ∀ b, L.Holo (B+1) Y b → ∀ p ∈ Icc 2 U, ∃ D : L.TestPath a b A B U p,
      D.M = M ∧ D.N = N := by
  classical
  have hA := H.pos.le.trans ha
  have hc : Real.pi/2 < 2 := by linarith [Real.pi_lt_four]
  have ht : ∀ᶠ x in s₀, ∀ i : Fin (n+1), i ≠ 0 → ∀ b, L.Holo (E.B x) Y b → L.Along (E.a x) b M A (E.B x) 2 U 1 N i 0 := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i = 0
    · exact Eventually.of_forall fun _ h => (h hi).elim
    exact (E.along H hi ha hN one_pos).mono fun _ hh _ => hh
  filter_upwards [ht,E.forward_rates Y,eventually_all.mpr (E.forward_deriv Y),
    eventually_all.mpr (fun i => E.holomorphic_geometry i Y U hc hA one_pos),
    eventually_all.mpr (fun i => E.holomorphic_band i Y U hA 1 le_rfl),
    eventually_all.mpr (fun i => E.forward_slab Y i (extent_pos M)),
    eventually_all.mpr (E.forward_strip H (Y := Y) (C := 2) ha hN one_pos)]
    with x ht hr hd hg hP hw hs a B b hb p hp
  have hb' := hb.on_smaller (show B ≤ B+1 by linarith)
  choose P hf hL ho hD horder hleft hzero hv hm hsector using fun i => hP i b hb p hp
  refine ⟨⟨M,N,H,ha,hp,hN,fun i u hu => (hr b hb' u hu i).1,
    fun i j hj u hu => (hr b hb' u hu i).2 _ hj,fun i hi => ht i hi b hb',
    fun i u hu => L.path_real _ (hb'.real (real_mem_window hu)) i,
    P,hf,hL,ho,hleft,hv,?_,fun i => ⟨hg i b hb p hp,hD i,hzero i,(ho _).symm ▸ hw i b hb,hd i b hb'⟩⟩,rfl,rfl⟩
  intro i z hz
  have hp := (hg i b hb p hp).at_height hz.1
  have he := hs i b hb' _ hz.1 _ ((le_div_iff₀ hp.turn.rate).mpr hz.2.1) (by
    simpa only [phase,point_re_im] using hz.2.2)
  simpa only [sideRe,point_re_im] using he

end Hilbert16.Flags.Layout.Horizon
