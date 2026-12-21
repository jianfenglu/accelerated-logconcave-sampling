import ColdStartV13.ComparisonTableTree
import ColdStartV13.GaussianObservationTwo

namespace ColdStartV13.V0806PhysicalHeatSplit
open Set Real
open ColdStartV13.Quadrature (node)
open ColdStartV13.QuadratureError (node_mem_unitInterval)
open ColdStartV13.ComparisonTableTree (rootRadius radius radius_bounds radius_output)
open ColdStartV13.VisitGrid ColdStartV13.VisitShift
open ColdStartV13.GaussianObservationTwo (noiseScale gainNorm)
noncomputable section
variable {p : ℕ} {q L : ℝ}

/-- The variance already consumed in the *physical* chronological heat
reference, using the root clock and actual W/G output gains on the path. -/
def paid (q L : ℝ) (i : Clock p) : List (Clock p)→ℝ
  | [] => (node ((2^p)^2) i/2)^2
  | j::l => paid q L i l+(radius q i l*tAt p (q^2) (outIndex j))^2+
      (radius q i l*θAt p (q^2) L (outIndex j))^2

theorem grid (hq : 0<q) (hQ : q^2≤1/2) (hL : 2≤L) (hp : 1≤p)
    (i : Clock p) (l : List (Clock p)) : paid q L i l+(radius q i l)^2=1 := by
  induction l with
  | nil =>
    have hi := node_mem_unitInterval ((2^p)^2) i
    have h : 0≤1-(node ((2^p)^2) i/2)^2 := by nlinarith [mul_nonneg hi.1 (sub_nonneg.mpr hi.2)]
    simp only [paid,radius,rootRadius,List.length_nil,pow_zero,mul_one,Real.sq_sqrt h]
    ring
  | cons j l ih =>
    let g := tAt p (q^2) (outIndex j)
    let b := θAt p (q^2) L (outIndex j)
    have hgeo := geometry (sq_pos_of_pos hq) hQ hL (outIndex j)
    have hR : (scale p (q^2) L (outIndex j))^2=1-g^2-b^2 := hgeo.radial_bounds.1
    change paid q L i l+(radius q i l*g)^2+(radius q i l*b)^2+(radius q i (j::l))^2=1
    rw [←radius_output (L:=L) hq hQ hp i j l,mul_pow,mul_pow,mul_pow,hR]
    linear_combination ih

theorem signed (hq : 0<q) (hQ : q^2≤1/2) (hL : 2≤L) (hp : 1≤p)
    (i : Clock p) (l : List (Clock p)) (v w : Icc (0:ℝ) 1) :
    let a := time p (q^2) v
    let b := tilt (q^2) L w
    let r := radius q i l
    a^2+b^2<1 ∧ 0<r*noiseScale a b ∧
    paid q L i l+(r*a)^2+(r*b)^2+(r*noiseScale a b)^2=1 := by
  intro a b r
  have ht := time_bounds p (q^2) v.2.1 v.2.2
  have hg : Geometry (q^2) L a b :=
    ⟨sq_pos_of_pos hq,hQ,hL,ht.1,ht.2,tilt_abs (by linarith) w.2.1 w.2.2⟩
  have hw : 0<radial a b := lt_of_lt_of_le (by positivity : 0<q^2/2) hg.radial_bounds.2.2.1
  have hrad : noiseScale a b=radial a b := by
    unfold noiseScale gainNorm radial
    rw [Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    congr 1
    ring
  refine ⟨by nlinarith [hg.radial_bounds.1,sq_pos_of_pos hw],?_,?_⟩
  · rw [hrad]
    exact mul_pos (radius_bounds hq hQ i l).1 hw
  · rw [hrad,mul_pow,mul_pow,mul_pow,hg.radial_bounds.1]
    have h := grid hq hQ hL hp i l
    change paid q L i l+r^2=1 at h
    linear_combination h

#print axioms grid
#print axioms signed
end
end ColdStartV13.V0806PhysicalHeatSplit
