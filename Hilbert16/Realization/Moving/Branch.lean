module

public import Hilbert16.Realization.Moving.Budget

@[expose] public section

/-! The moving branch agrees with its raw realization on all
sufficiently small collars. In particular this agreement can
be used separately on each individual path. -/

noncomputable section

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}

open Expansion

variable {Y : Type} [Zero Y] (R : β → TestPath.Bands Y) {t M : ℝ} {I : Finset ℝ} {w : List ℝ}

def Same (i : Fin (n+1)) (G F : β × ℂ → ℂ) :=
  ∀ᶠ ε in 𝓝[>] 0, ∀ x z, z ∈ T.collar i ε x → G (x,z) = F (x,z)

lemma patch_same (hj : j ≤ i) (he : ε ∈ Ioc (0:ℝ) 1) : T.Same j (T.patch i ε G F) F := by
  filter_upwards [TestPath.small_parameters (half_pos he.1)] with δ hd x z hz
  exact T.patch_outer ((T.D x).blend_zero he ((T.D x).collar_outside hj he hd.2 hz)).eq_of_nhds

structure Passable (i : Fin (n+1)) (k : ℕ) (w : List ℝ) (G : β × ℂ → ℂ) : Prop where
  length : w.length + i.val = n
  valid : ∀ᶠ x in m, (R x).admissible w
  regular : T.Regular i k (T.zone i) G
  agrees : T.Same i G (raw R w)

variable {R T}

lemma Same.moving (h : T.Same i G F) (k) : ∀ᶠ ε in 𝓝[>] 0, G =ᶠ[T.points k (T.collar i ε)] F :=
  h.mono fun _ hh => (T.here _ _).mono fun x hx => hh x.1 x.2 hx.1

omit [Zero Y] in
lemma Passable.later (hb : T.Passable R i k w G) (hl : k ≤ h) : T.Passable R i h w G :=
  ⟨hb.length,hb.valid,hb.regular.restrict (T.later hl),hb.agrees⟩

lemma Passable.flat [Driven drift] (hb : T.Passable R i k w G) (h : T.Expands R) (hz : ZeroAt (m := m) R w) :
    T.Flat i G := by
  filter_upwards [hb.valid,hb.regular.fixed,h,hz] with x hv hr he hz
  let H : (T.D x).Node (R x) := ⟨i,w,hb.length,hv,sectionAt x G,hr,
    hb.agrees.mono fun _ hh => (far_mem _).mono fun z hz => hh x z hz⟩
  exact ((T.D x).chart (R x)).flat he.allOrders (i := H) hz

omit [Zero Y] in
lemma Passable.isolation (hb : T.Passable R i k w G)
    (hi : (T.collars i k).isolates (raw R w) (child R w) t) :
    ∀ᶠ ε in 𝓝[>] 0, Decays (T.points k (T.collar i ε)) (T.V i) (weight (T.Z i) t * G-child R w t) := by
  filter_upwards [hi,hb.agrees.moving k] with ε he hG
  obtain ⟨c,hc,X,hX⟩ := he
  refine ⟨c,hc,X,?_⟩
  filter_upwards [hX,hG] with x hX hG
  rw [Pi.sub_apply,Pi.mul_apply,hG]
  exact hX

variable [m.NeBot]

omit [Zero Y] in
lemma Passable.normalize [Driven drift] (hb : T.Passable R i k w G) (he : ε ∈ Ioc (0:ℝ) 1) (t) :
    T.Regular i k (T.core i ε) (weight (T.Z i) t * G) :=
  (hb.regular.restrict (T.core_zone _ _ he)).normalize (T.core_zone _ _ he) t

lemma Passable.advance [Driven drift] (hb : T.Passable R i k w G) (hi : i ≠ 0) (ha : T.Budget R i w t I)
    {s : ℝ} (hs : s ∈ I) (he : (T.collars i k).isolates (raw R w) (child R w) s) :
    ∃ ε ∈ Ioc (0:ℝ) (1/4),
      T.Passable R (prev i) (k+1) (w ++ [s]) (T.patch i ε (weight (T.Z i) s * G) (child R w s)) := by
  obtain ⟨hv,hF⟩ := ha.next hi s hs
  obtain ⟨ε,⟨hε,he⟩,h'⟩ := (((TestPath.small_parameters (by norm_num : (0:ℝ)<1/4)).and (hb.isolation he)).and hF.extend).exists
  have hh := prev_lt hi
  refine ⟨ε,hε,?_,hv,h' hε (hb.normalize (TestPath.full hε) s)
    he,T.patch_same hh.le (TestPath.full hε)⟩
  have hl := hb.length
  simp only [List.length_append,List.length_singleton,prev]
  change i.val - 1 < i.val at hh
  omega

lemma Passable.earlier [Driven drift] (hb : T.Passable R i k w G) (ha : T.Budget R i w t I) (h : T.Expands R)
    {s : ℝ} (hs : s ∈ I) (hst : s < t) (he : (T.collars i k).isolates (raw R w) (child R w) s) :
    (T.collars i (k+3)).small (child R w s) := by
  by_cases hi : i = 0
  · exact T.small_later (Nat.zero_le _) (Collars.small_congr (T.collars i 0).small_zero (ha.zero hi s hs hst))
  obtain ⟨ε,hε,hG⟩ := hb.advance hi ha hs he
  have hf := hG.flat h (ha.earlier hi s hs hst)
  have hh := hG.regular.small hi hf
  exact Collars.small_congr hh (T.patch_match le_rfl (TestPath.full hε) _)

/-- At most three stages are consumed per earlier child. The
bound does not depend on its chosen junction. -/
theorem Passable.isolate [Driven drift] (hb : T.Passable R i k w G) (ha : T.Budget R i w t I) (h : T.Expands R) :
    (T.collars i (k+3*I.card)).isolates (raw R w) (child R w) t := by
  classical
  let J := fun a : ℝ => I.filter (fun b => b < a)
  let d := fun a => k+3*(J a).card
  have hmono {a b : ℝ} (hb : b ∈ I) (h : b < a) : d b + 3 ≤ d a := by
    have hs : J b ⊆ J a := by
      intro s hs
      obtain ⟨hs,ht⟩ := Finset.mem_filter.mp hs
      exact Finset.mem_filter.mpr ⟨hs,ht.trans h⟩
    have h₁ : b ∈ J a := Finset.mem_filter.mpr ⟨hb,h⟩
    have h₂ : b ∉ J b := by simp [J]
    have hc := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hs,fun e => h₂ (e.symm ▸ h₁)⟩)
    unfold d
    omega
  have h₀ : d t ≤ k+3*I.card := by
    unfold d
    gcongr
    exact Finset.filter_subset _ _
  refine T.isolates_later h₀ ?_
  let S := (I : Set ℝ) ∩ Iic t
  have hw : S.WellFoundedOn (· < ·) := (I.finite_toSet.subset inter_subset_left).wellFoundedOn
  refine hw.induction (P := fun a => (T.collars i (d a)).isolates (raw R w) (child R w) a) ⟨ha.mem,le_refl t⟩ ?_
  intro a ha' ih
  obtain ⟨M,hM,htr⟩ := ha.transition (d a)
  refine Collars.isolate htr ha'.1 (lt_of_le_of_lt ha'.2 hM) fun b hb' hba => ?_
  have ht := hba.trans_le ha'.2
  exact T.small_later (hmono hb' hba)
    ((hb.later (show k ≤ d b by unfold d; omega)).earlier ha h hb' ht (ih b ⟨hb',ht.le⟩ hba))

end Hilbert16.Flags.Layout.Moving
