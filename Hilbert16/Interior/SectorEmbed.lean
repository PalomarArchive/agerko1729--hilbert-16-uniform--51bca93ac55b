module

public import Hilbert16.Interior.SectorSigns
public import Hilbert16.Interior.LinkUniformSmall

@[expose] public section

/-! # Preserving both endpoints under an enlargement of the ordered scales -/

noncomputable section
open Set Function Filter Topology
namespace Hilbert16.Flags.Layout.Canvas
open Transfer
variable {α β : Type} {l : Filter α} {m : Filter β} {f : Frame α} {g : Frame β} {n q : ℕ}
  {L : Layout f l n} {H : Layout g m q} {r : Fin (n+1)}
  {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {bg : Fin (n+1) → Y → ℂ} {c : Fin (q+1) → X → ℂ} {J : Set Y} {K : Set X}
  {V : L.View bg J r} {D : Pivots L r}
variable (R : L.RateMap H) (hR : R.Faithful)
open scoped Classical

lemma carry_logged {a : Fin (n+1) → ℝ} (h : logged L a) : logged H (R.carry a) := by
  intro i hi
  by_contra hn
  apply hi
  simp only [RateMap.carry,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases he : a j=0
  · rw [he,zero_mul]
  have ht : i ≠ R.index j := fun hh => hn (hh.symm ▸ R.dep _ (h j he))
  simp [ht]

namespace Pivots
variable (D)
def embed : Pivots H (R.index r) where
  high := R.dep _ D.high
  t := if D.t=0 then 0 else R.index D.t
  lt := by
    split
    · exact (Fin.zero_le _).trans_lt (R.inc D.lt)
    exact R.inc D.lt
  valid := by
    split
    · exact fun h => (h rfl).elim
    exact fun _ => R.dep _ (D.valid ‹_›)
  full := by
    have h := carry_logged R D.full
    rw [hR _ D.high]
    split
    · rw [zero_coeff,sub_zero]
      rwa [show D.t = 0 from ‹_›,zero_coeff,sub_zero] at h
    rw [hR _ (D.valid ‹_›)]
    simpa only [RateMap.carry,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib] using h
  u := D.u
  small := D.small
  v := D.v
  large := D.large

lemma embed_zero : (D.embed R hR).t=0 ↔ D.t=0 := by
  change (if D.t=0 then 0 else R.index D.t)=0 ↔ _
  by_cases he : D.t=0
  · simp [he]
  have hv := (Fin.zero_le _).trans_lt (R.inc (Fin.pos_iff_ne_zero.mpr he))
  simp [he,hv.ne']

end Pivots

namespace Gauge
variable (G : Gauge D V) {W : H.View c K (R.index r)} {p : X → Y}
  (hp : AnalyticOnNhd ℂ p K) (hk : MapsTo p K J)

def embed : Gauge (D.embed R hR) W where
  primary := G.primary.embed R hp hk le_rfl
  secondary := G.secondary.embed R hp hk D.lt.le
  delta := G.delta ∘ p
  hol _ hx := (G.hol _ (hk hx)).comp (hp _ hx)
  small _ hx := G.small _ (hk hx)
  near ht _ hx := G.near ((D.embed_zero R hR).mp ht) _ (hk hx)

theorem embed_site (w : Point q X) :
    (G.embed (W:=W) R hR hp hk).site w = G.site (R.project p w) := by
  have hv : (G.embed (W:=W) R hR hp hk).len w = G.len (R.project p w) :=
    G.primary.embed_high (W:=W) R hp hk le_rfl _ w
  unfold site
  rw [hv]
  unfold Gauge.q
  by_cases he : D.t=0
  · rw [ite_eq_left ((D.embed_zero R hR).mpr he),ite_eq_left he]; rfl
  have hn := mt (D.embed_zero R hR).mp he
  rw [ite_eq_right hn,ite_eq_right he,show (D.embed R hR).t=R.index D.t from ite_eq_right he]
  change ((G.secondary.embed (W:=W) R hp hk D.lt.le).high (R.index D.t) D.u w,_) = _
  rw [G.secondary.embed_high (W:=W) R hp hk D.lt.le]; rfl

theorem embed_optional (x : X) : (G.embed (W:=W) R hR hp hk).optional x = G.optional (p x) := by
  simp only [optional,centre,D.embed_zero R hR]
  rfl

end Gauge
end Hilbert16.Flags.Layout.Canvas
