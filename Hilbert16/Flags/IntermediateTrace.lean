module

public import Hilbert16.Flags.ZoneHolomorphic

@[expose] public section

/-! Intermediate realizations need not extend to the axis.
Their vertical Taylor estimates use the germ of the actual root. -/

noncomputable section
open Function Set Filter Topology
namespace Hilbert16.Flags.DiscEstimate

structure TinySpan (f : ℂ → ℂ) (a : ℂ) (N : ℕ) (ε : ℝ) (z : ℂ) : Prop where
  analytic : AnalyticAt ℂ f (z.re:ℂ)
  coeff : ∀ j ≤ N,‖iteratedDeriv j f (z.re:ℂ)/(j.factorial:ℂ)‖ ≤ ε
  taylor : ‖a-poly f z.re N z‖ ≤ ε*|z.im|^N

variable {f g : ℂ → ℂ} {z a b : ℂ} {N : ℕ} {ε : ℝ}
lemma TinyJet.span (h : TinyJet f N ε z) : TinySpan f (f z) N ε z :=
  ⟨h.analytic,h.coeff,h.taylor⟩

lemma TinySpan.congr (h : TinySpan f a N ε z) (he : f =ᶠ[𝓝 (z.re:ℂ)] g) (ha : a = b) :
    TinySpan g b N ε z := by
  refine ⟨h.analytic.congr he,fun k hk => ?_,?_⟩
  · rw [← he.iteratedDeriv_eq];exact h.coeff k hk
  simpa only [poly,← he.iteratedDeriv_eq,← ha] using h.taylor

end Hilbert16.Flags.DiscEstimate
namespace Hilbert16.Flags.Layout.Moving
open DiscEstimate Expansion
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {n : ℕ}
  {L : Layout f l n} {A B U p : ℝ} {drift : Option ℝ} (T : L.Moving m A B U p drift)
  {i j : Fin (n+1)} {k d : ℕ} {G F : β × ℂ → ℂ} {δ : ℝ}
  {Y : Type} {R : β → TestPath.Bands Y} {w : List ℝ}

def Shadows (k : ℕ) (i : Fin (n+1)) (G F : β × ℂ → ℂ) :=
  ∀ᶠ δ in 𝓝[>] (0:ℝ),G =ᶠ[T.points k (T.active i δ)] F

def TraceTo (k : ℕ) (i : Fin (n+1)) (G F : β × ℂ → ℂ) :=
  ∀ᶠ δ in 𝓝[>] (0:ℝ),∀ N,∀ ε > 0,∀ᶠ x in T.points k (T.active i δ),
    AnalyticAt ℂ (sectionAt x.1 G) (x.2.re:ℂ) → TinySpan (sectionAt x.1 G) (F x) N ε x.2

def CenterTails (T : L.Moving m A B U p) (R : β → TestPath.Bands Y) (k : ℕ) (w : List ℝ) (i : Fin (n+1)) :=
  ∀ j ≤ i,T.FastTail R j k (w++List.replicate (i.val-j.val) 0) (raw R (w++List.replicate (i.val-j.val) 0))

lemma patch_shadow (hi : i ≠ 0) (he : δ ∈ Ioc (0:ℝ) (1/4)) :
    T.Shadows k (prev i) (T.patch i δ G F) F := by
  filter_upwards [TestPath.small_parameters he.1] with ε hε
  filter_upwards [T.here _ _] with x hx
  exact T.patch_outer ((T.D x.1).blend_zero (TestPath.full he) (fun hz => hx.1.2 _ (prev_lt hi)
    ((T.D x.1).core_antitone (TestPath.full he) ⟨hε.1,hε.2.trans (TestPath.full he).2⟩ hε.2 hz))).eq_of_nhds

variable {T}
lemma FastTail.congr_shadow {T : L.Moving m A B U p} (h : T.FastTail R i k w F) (he : T.Shadows k i G F) :
    T.FastTail R i k w G := by
  obtain ⟨δ,he,hd⟩ := (he.and (TestPath.small_parameters one_pos)).exists
  obtain ⟨c,hc,C,h⟩ := h
  refine ⟨c,hc,C,?_⟩
  filter_upwards [h,he.filter_mono (T.flank_active i k hd)] with x h he
  by_cases hi : i=0 <;> simpa only [hi,↓reduceIte,Pi.sub_apply,he] using h

lemma center_cons (hi : i ≠ 0) (hj : j ≤ prev i) :
    w ++ List.replicate (i.val-j.val) (0:ℝ) = w ++ [0] ++ List.replicate ((prev i).val-j.val) 0 := by
  have he : (prev i).val+1 = i.val := by have ht := prev_lt hi;change i.val-1+1=_;change i.val-1 < i.val at ht;omega
  rw [show i.val-j.val = ((prev i).val-j.val)+1 by omega,List.replicate_succ,List.append_assoc]
  rfl

lemma CenterTails.lower {T : L.Moving m A B U p} (h : T.CenterTails R k w i) (hi : i ≠ 0) (hd : k ≤ d) :
    T.CenterTails R d (w++[0]) (prev i) := by
  intro j hj
  rw [← center_cons hi hj]
  exact decay_flank_later (h j (hj.trans (prev_lt hi).le)) hd

end Hilbert16.Flags.Layout.Moving
