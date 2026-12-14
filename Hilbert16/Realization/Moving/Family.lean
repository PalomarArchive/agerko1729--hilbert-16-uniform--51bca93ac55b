module

public import Hilbert16.Realization.Shift
public import Hilbert16.Realization.Chart

@[expose] public section

/-! Receding families. The targets may move between paths or
recede along a single path. One stage is a shift by ten in
the real path parameter. -/

noncomputable section

namespace Hilbert16.Flags.Layout

open Set Filter Topology

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ}

structure Moving (L : Layout f l n) (m : Filter β) (A B U p : ℝ) (drift : Option ℝ := none) where
  a : β → α
  b : β → Fin (n+1) → ℂ → ℂ
  D : ∀ x, L.TestPath (a x) (b x) A B U p drift
  M : ℝ
  N : ℕ
  common : ∀ x, (D x).M = M ∧ (D x).N = N
  d : β → ℝ
  start : ∀ x, -B < d x
  large : ∀ i, Tendsto (fun x => L.realPath (a x) (b x) i (d x)) m atTop
  gaps : ∀ i j, j < i → Tendsto (fun x => (L.realPath (a x) (b x) i - L.realPath (a x) (b x) j) (d x))
    m atTop

abbrev Roaming (L : Layout f l n) (m : Filter β) (A B U p r : ℝ) := L.Moving m A B U p (some r)

def TestPath.moving {a : α} {b : Fin (n+1) → ℂ → ℂ} (D : L.TestPath a b A B U p drift) :
    L.Moving (atTop : Filter ℝ) A B U p drift where
  a _ := a
  b _ := b
  D _ := D
  M := D.M
  N := D.N
  common _ := ⟨rfl,rfl⟩
  d u := max (-B+1) u
  start _ := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  large i := (PointRate.grows (D.rates i)).comp (tendsto_atTop_mono (le_max_right _) tendsto_id)
  gaps i j hj := (PointRate.grows (D.gaps i j hj)).comp (tendsto_atTop_mono (le_max_right _) tendsto_id)

end Hilbert16.Flags.Layout

namespace Hilbert16.Flags.Layout.Moving

open Set Filter Topology Gluing

variable {α β : Type*} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {drift : Option ℝ} {L : Layout f l n} {A B U p : ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k h : ℕ} {O P : β → Set ℂ} {G F : β × ℂ → ℂ} {ε δ : ℝ}

def stage (k : ℕ) (x : β) := T.d x + 10*k

lemma stage_start (k x) : T.d x ≤ T.stage k x := le_add_of_nonneg_right (by positivity)

lemma back (k x) : -B < T.stage k x := (T.start x).trans_le (T.stage_start _ _)

lemma stage_mono (hh : k ≤ h) (x) : T.stage k x ≤ T.stage h x := by unfold stage; gcongr

lemma shift (k x) : T.stage (k+1) x = T.stage k x + 10 := by simp [stage]; ring

def area (k : ℕ) (O : β → Set ℂ) : Set (β × ℂ) :=
  {x | x.2 ∈ O x.1 ∧ T.stage k x.1 ≤ x.2.re}

def points (k : ℕ) (O : β → Set ℂ) : Filter (β × ℂ) := comap Prod.fst m ⊓ 𝓟 (T.area k O)

lemma every {P : β × ℂ → Prop} :
    (∀ᶠ x in T.points k O, P x) ↔ ∀ᶠ x in m, ∀ z ∈ O x, T.stage k x ≤ z.re → P (x,z) := by
  rw [points,eventually_inf_principal,eventually_comap]
  constructor
  · exact fun h => h.mono fun x h z hz hu => h (x,z) rfl ⟨hz,hu⟩
  intro h
  filter_upwards [h] with x h w hw hz
  obtain ⟨y,z⟩ := w
  change y = x at hw
  subst y
  exact h z hz.1 hz.2

lemma anchor (k O) : Tendsto Prod.fst (T.points k O) m := tendsto_comap.mono_left inf_le_left

lemma here (k O) : ∀ᶠ x in T.points k O, x ∈ T.area k O :=
  (eventually_mem_principal _).filter_mono inf_le_right

lemma points_le (hh : k ≤ h) (ho : ∀ᶠ x in T.points h P, x.2 ∈ O x.1) :
    T.points h P ≤ T.points k O := by
  refine le_inf inf_le_left (le_principal_iff.mpr ?_)
  filter_upwards [ho,T.here h P] with x ho hx using ⟨ho,(T.stage_mono hh _).trans hx.2⟩

lemma later (hh : k ≤ h) : T.points h O ≤ T.points k O :=
  T.points_le hh ((T.here h O).mono fun _ hx => hx.1)

lemma points_on {g : β × ℂ → Prop} (hg : ∀ᶠ x in T.points k O, g x) (P : β → Set ℂ) :
    ∀ᶠ x in T.points k P, x.2 ∈ O x.1 → g x :=
  T.every.mpr ((T.every.mp hg).mono fun _ h z _ hu hz => h z hz hu)

def sector (i : Fin (n+1)) (x : β) := (T.D x).sector i
def zone (i : Fin (n+1)) (x : β) := (T.D x).zone i
def core (i : Fin (n+1)) (ε : ℝ) (x : β) := (T.D x).core i ε
def rim (i : Fin (n+1)) (x : β) := (T.D x).rim i
def collar (i : Fin (n+1)) (ε : ℝ) (x : β) := L.goodCollar (T.a x) (T.b x) i ε

def Z (i : Fin (n+1)) (x : β × ℂ) := (T.D x.1).Z i x.2
def V (i : Fin (n+1)) (x : β × ℂ) := L.junctionWeight (T.a x.1) (T.b x.1) i x.2.re
def val (i : Fin (n+1)) (x : β × ℂ) := L.realPath (T.a x.1) (T.b x.1) i x.2.re

def sectionAt (x : β) (G : β × ℂ → ℂ) := fun z => G (x,z)

def delta (G : β × ℂ → ℂ) (x : β × ℂ) := CauchyGreen.dbar (sectionAt x.1 G) x.2

lemma val_large (i k O) : Tendsto (T.val i) (T.points k O) atTop := by
  refine tendsto_atTop_mono' _ ?_ ((T.large i).comp (T.anchor k O))
  filter_upwards [T.here k O] with x hx
  have hu := (T.stage_start k _).trans hx.2
  have hb := (T.start x.1).le
  exact ((T.D _).logRate i).mono (convex_Ici _) hb (hb.trans hu) hu

lemma gap_large (hj : j < i) (k O) : Tendsto (T.val i - T.val j) (T.points k O) atTop := by
  refine tendsto_atTop_mono' _ ?_ ((T.gaps _ _ hj).comp (T.anchor k O))
  filter_upwards [T.here k O] with x hx
  have hu := (T.stage_start k _).trans hx.2
  have hb := (T.start x.1).le
  exact ((T.D _).gapRate hj).mono (convex_Ici _) hb (hb.trans hu) hu

lemma stage_large (i k) :
    Tendsto (fun x => L.realPath (T.a x) (T.b x) i (T.stage k x)) m atTop :=
  tendsto_atTop_mono (fun x => ((T.D x).logRate i).mono (convex_Ici _)
    (T.start x).le (T.back k x).le (T.stage_start k x)) (T.large i)

lemma v_large (i k O) : Tendsto (T.V i) (T.points k O) atTop := by
  have h := (Real.tendsto_exp_atTop.comp ((T.val_large i k O).atTop_div_const two_pos)).atTop_div_const
    (by norm_num : (0:ℝ)<16)
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [T.here k O] with x hx
  exact (div_le_iff₀ (by norm_num)).mpr ((((T.D _).logRate i).exp_weight
    ((T.back _ _).le.trans hx.2)).trans_eq (mul_comm _ _))

end Hilbert16.Flags.Layout.Moving
