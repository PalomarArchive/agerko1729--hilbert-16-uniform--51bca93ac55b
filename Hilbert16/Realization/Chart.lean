module

public import Hilbert16.Realization.Terminal
public import Hilbert16.Expansion.Quasianalytic

@[expose] public section

/-! Constructing the chart in Theorem 6.2 from band functions on
one fixed holomorphic test. The input contains estimates on the raw
branches only. The glued node retains the chosen function and its
agreement with the band on all sufficiently small fixed collars. -/

noncomputable section

namespace Hilbert16.Flags.Layout.TestPath

open Set Filter Topology Gluing

variable {α : Type*} {l : Filter α} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {a : α} {b : Fin (n+1) → ℂ → ℂ} {A B U p : ℝ}
  (D : L.TestPath a b A B U p drift) {i j : Fin (n+1)} {z : ℂ} {ε δ : ℝ}

open Expansion

variable {Y : Type} [Zero Y]

structure Bands (Y : Type) where
  band : List ℝ → ℂ → ℂ
  array : List ℝ → Y
  admissible : List ℝ → Prop := fun _ => True

variable (R : Bands Y)

def Bands.child (w : List ℝ) (t : ℝ) := R.band (w ++ [t])

/-- The two estimates needed from an incoming coefficient. -/
structure Patchable (i : Fin (n+1)) (F : ℂ → ℂ) : Prop where
  growth : ∀ᶠ ε in 𝓝[>] 0, Subexponential ((D.collarData i).collars.points ε) (D.collarData i).collars.V F
  extend : ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ {G : ℂ → ℂ}, ε ∈ Ioc (0:ℝ) (1/4) → D.Regular i (D.core i ε) G →
    Decays (far (L.goodCollar a b i ε)) (fun z => L.junctionWeight a b i z.re) (G-F) →
    D.Regular (prev i) (D.zone (prev i)) (D.patch i ε G F)

lemma patchable (hi : i ≠ 0) {F : ℂ → ℂ} (h : D.Regular (prev i) (D.rim i) F) : D.Patchable i F :=
  ⟨D.outer_child hi h.growth,.of_forall fun _ _ he hg hs => D.patch_regular hi he hg h hs⟩

/-- A coefficient extends the normalization or is a bounded terminal germ. -/
structure Incoming (i : Fin (n+1)) (w : List ℝ) (t : ℝ) : Prop where
  next : i ≠ 0 → R.admissible (w ++ [t]) ∧ D.Patchable i (R.child w t)
  bounded : i = 0 → D.BoundedOnCollars i (R.child w t)
  zero : i = 0 → R.array (w ++ [t]) = 0 → ∀ᶠ ε in 𝓝[>] 0,
    (fun _ => (0:ℂ)) =ᶠ[(D.collarData i).collars.points ε] R.child w t

/-- Finite expansion on good collars, before normalization. -/
structure RawBudget (i : Fin (n+1)) (w : List ℝ) (t M : ℝ) (I : Finset ℝ) : Prop where
  mem : t ∈ I
  order : t < M
  remainder : ∀ᶠ ε in 𝓝[>] 0, Expansion.Estimate (far (L.goodCollar a b i ε)) (L.reScale a b i)
    ((D.collarData i).collars.remainder (R.band w) (R.child w) I) M
  children : ∀ s ∈ I, D.Incoming R i w s

/-- Raw all-order hypotheses for formally vanishing subtrees. -/
def Expands : Prop :=
  ∀ i w, w.length + i.val = n → R.admissible w → (∀ e, R.array (w ++ e) = 0) →
    ∀ N > (0:ℝ), ∃ t M I, N ≤ t ∧ D.RawBudget R i w t M I

structure Node : Type where
  index : Fin (n+1)
  word : List ℝ
  length : word.length + index.val = n
  valid : R.admissible word
  G : ℂ → ℂ
  regular : D.Regular index (D.zone index) G
  agrees : ∀ᶠ ε in 𝓝[>] 0, G =ᶠ[far (L.goodCollar a b index ε)] R.band word

def chart : Chart (D.Node R) Y where
  level h := ⟨h.G,D.scale h.index,Eventually.of_forall fun _ => (Real.exp_pos _).le,
    (D.collarData h.index).collars,R.band h.word,R.child h.word⟩
  depth h := h.index.val
  array h e := R.array (h.word ++ e)

def root (hv : R.admissible []) (hg : D.Regular (Fin.last n) (D.zone (Fin.last n)) (R.band [])) :
    D.Node R := ⟨Fin.last n,[],by simp,hv,_,hg,Eventually.of_forall fun _ => .rfl⟩

variable {D R} {w : List ℝ} {t M : ℝ} {I : Finset ℝ}

lemma RawBudget.transition (h : D.RawBudget R i w t M I) :
    (D.collarData i).collars.transition (R.band w) (R.child w) I M := by
  refine ⟨h.remainder,fun s hs => ?_⟩
  by_cases hi : i = 0
  · exact D.bounded_child ((h.children s hs).bounded hi)
  · exact ((h.children s hs).next hi).2.growth

namespace Node

variable (H : D.Node R)

def weighted (t : ℝ) := weight (D.Z H.index) t * H.G

omit [Zero Y] in
lemma weighted_ray (t : ℝ) : ((D.chart R).level H).Normalizes t (H.weighted t) := by
  filter_upwards [eventually_ge_atTop (-B)] with u hu
  rw [weighted,Pi.mul_apply,D.weight_ray H.index t hu]
  rfl

omit [Zero Y] in
lemma weighted_regular [Driven drift] (t) (he : ε ∈ Ioc (0:ℝ) 1) :
    D.Regular H.index (D.core H.index ε) (H.weighted t) :=
  (H.regular.restrict (D.core_zone H.index he)).normalize (D.core_zone _ he) t

omit [Zero Y] in
lemma weighted_isolate (h : (D.collarData H.index).collars.isolates (R.band H.word) (R.child H.word) t) :
    ∀ᶠ ε in 𝓝[>] 0, Decays (far (L.goodCollar a b H.index ε)) (fun z => L.junctionWeight a b H.index z.re)
      (H.weighted t - R.child H.word t) := by
  filter_upwards [h,H.agrees] with ε h he
  obtain ⟨c,hc,X,hX⟩ := h
  refine ⟨c,hc,X,?_⟩
  filter_upwards [hX,he] with z hX he
  rw [Pi.sub_apply,weighted,Pi.mul_apply,he]
  exact hX

theorem advance [Driven drift] (h : D.Incoming R H.index H.word t)
    (hs : (D.collarData H.index).collars.isolates (R.band H.word) (R.child H.word) t) :
    (D.chart R).Terminal H t ∨ ∃ H', (D.chart R).Next H t H' := by
  have hh := (small_parameters (by norm_num : (0:ℝ)<1/4)).and (H.weighted_isolate hs)
  by_cases hi : H.index = 0
  · obtain ⟨ε,⟨he,hs⟩,hb⟩ := (hh.and (h.bounded hi)).exists
    obtain ⟨J,hJ⟩ := D.finish (full he) (H.weighted_regular t (full he)) hb hs
    exact .inl ⟨congrArg Fin.val hi,h.zero hi,_,J,H.weighted_ray _,hJ⟩
  obtain ⟨hv,hF⟩ := h.next hi
  obtain ⟨ε,⟨he,hs⟩,hε⟩ := (hh.and hF.extend).exists
  have hj := prev_lt hi
  have hl : (H.word ++ [t]).length + (prev H.index).val = n := by
    have h := H.length
    change H.index.val-1 < H.index.val at hj
    simp only [List.length_append,List.length_singleton,prev]
    omega
  let H' : D.Node R := ⟨prev H.index,H.word ++ [t],hl,hv,_,hε he
    (H.weighted_regular t (full he)) hs,D.patch_match hj.le (full he)⟩
  refine .inr ⟨H',hj,?_,?_,D.patch_match le_rfl (full he),?_⟩
  · intro e
    change R.array ((H.word ++ [t]) ++ e) = _
    rw [List.append_assoc]
    rfl
  · exact (D.patch_ray (i := H.index) (G := H.weighted t) (F := R.child H.word t) he).and
      (H.weighted_ray t) |>.mono fun _ h => h.1.trans h.2
  · exact H'.regular.targets hi rfl

theorem budget [Driven drift] (h : D.RawBudget R H.index H.word t M I) : (D.chart R).Budget H t M I :=
  ⟨h.mem,h.order,h.transition,fun s hs _ he => H.advance (h.children s hs) he⟩

end Node

/-- No estimates on glued nodes are assumed. -/
theorem Expands.allOrders [Driven drift] (h : D.Expands R) : (D.chart R).AllOrders := by
  intro H hH N hN
  obtain ⟨t,M,I,ht,hb⟩ := h H.index H.word H.length H.valid hH N hN
  exact ⟨t,M,I,ht,H.budget hb⟩

end Hilbert16.Flags.Layout.TestPath
