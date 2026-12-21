import ColdStartV13.Precision
import ColdStartV13.VisitPrecisionAverage
namespace ColdStartV13.VisitTerminalOriginalCapDyadic
open Set Real
open ColdStartV13.VisitPrecisionAverage (endPoint)
noncomputable section
set_option maxHeartbeats 550000

/- Exact numeral absorption from VisitTerminalTailDyadic; kept separate from the full score imports. -/
private theorem qInv_pow_le {A K s j : ℕ} (hd : K=2^s) (hA : 90≤A) (hcut : A^2≤K)
    (hj : j≤38000) :
    (Precision.q A K)⁻¹^j≤(2:ℝ)^(19*Precision.bits A K s) := by
  have hA₂ : 90^2≤A^2 := Nat.pow_le_pow_left hA _
  have hJK : 4*j≤19*K := by omega
  have hq : (Precision.q A K)⁻¹=(2:ℝ)^(s*A*4*K) := by
    unfold Precision.q Precision.n Precision.M₀
    rw [inv_inv,hd]
    push_cast
    simp only [←pow_mul]
  rw [hq,←pow_mul]
  apply pow_le_pow_right₀ (by norm_num)
  calc
    s*A*4*K*j = (s*A*K)*(4*j) := by ring
    _ ≤ (s*A*K)*(19*K) := Nat.mul_le_mul_left _ hJK
    _ = 19*Precision.bits A K s := by unfold Precision.bits; ring

private theorem price_plus_one {A K s j : ℕ} (hd : K=2^s) (hA : 90≤A) (hcut : A^2≤K)
    (hj : j≤38000) (hL : 1≤Precision.bits A K s) :
    (Precision.q A K)⁻¹^j+1≤(2:ℝ)^(20*(Precision.bits A K s:ℝ)) := by
  let L := Precision.bits A K s
  have h₁ : 1≤(2:ℝ)^(19*L) := one_le_pow₀ (by norm_num)
  calc
    _ ≤ (2:ℝ)^(19*L)+(2:ℝ)^(19*L) := add_le_add (qInv_pow_le hd hA hcut hj) h₁
    _ = (2:ℝ)^(19*L+1) := by rw [pow_succ]; ring
    _ ≤ (2:ℝ)^(20*L) := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = _ := by rw [←Real.rpow_natCast]; norm_cast


/-- The original dyadic schedule pays the whole upper +4 precision window
even before applying a rough q-polynomial mark price. -/
theorem schedule {A K s:ℕ}(hd:K=2^s)(hA:90≤A)(hcut:A^2≤K):
    let r:=(Precision.q A K)⁻¹
    90≤r ∧ endPoint (Precision.bits A K s)+4≤r:=by
  intro r
  have hb:8100≤K:=(Nat.pow_le_pow_left hA 2).trans hcut
  have hK:(8100:ℝ)≤K:=by exact_mod_cast hb
  have hK₁:(1:ℝ)≤K:=by linarith
  have Kpos:1≤K:=by omega
  have Lcap: (Precision.bits A K s:ℝ)≤(K:ℝ)^3:=by
    exact_mod_cast (Precision.bits_le (by omega : 16≤K) hd hcut)
  have qbig:(K:ℝ)^4≤r:=by
    dsimp [r,Precision.q,Precision.n,Precision.M₀]
    rw [inv_inv]
    push_cast
    simp only [←pow_mul]
    apply pow_le_pow_right₀ hK₁
    calc
      4=1*4*1:=by norm_num
      _≤A*4*K:=Nat.mul_le_mul (Nat.mul_le_mul (by omega : 1≤A) le_rfl) Kpos
  have Kcube:(14:ℝ)≤(K:ℝ)^3:=
    (show (14:ℝ)≤14^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) (by linarith) 3)
  have pB:endPoint (Precision.bits A K s)+4≤(K:ℝ)^4:=by
    calc
      _=100*(Precision.bits A K s:ℝ)+14:=by unfold endPoint;ring
      _≤100*(K:ℝ)^3+14:=by linarith
      _≤((100:ℝ)+1)*(K:ℝ)^3:=by linarith
      _≤(K:ℝ)*(K:ℝ)^3:=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _=(K:ℝ)^4:=by ring
  exact ⟨((show (90:ℝ)≤90^4 by norm_num).trans
    (pow_le_pow_left₀ (by norm_num) (by linarith) 4)).trans qbig,pB.trans qbig⟩

/-- Endpoint slack and the genuine Gaussian momentum price 3p·𝒦 are paid
on the same selected finite p. Q is the remaining joint rough array price,
not a new cap on the final terminal energies. -/
theorem actual {A K s j:ℕ}(hd:K=2^s)(hA:90≤A)(hcut:A^2≤K)(hL:1≤Precision.bits A K s)
    (hj:j+2≤38000){p I k M Q:ℝ}(hp:p∈Icc 10 (endPoint (Precision.bits A K s)+4))
    (hI:0≤I)(hk:0≤k)
    (hQ:Q≤(Precision.q A K)⁻¹^j*(1+I+k))(hM:M≤18*(I+Q+3*p*k)):
    M+(2:ℝ)^(-4*(Precision.bits A K s:ℝ))≤(2:ℝ)^(20*(Precision.bits A K s:ℝ))*(1+I+k):=by
  let r:=(Precision.q A K)⁻¹
  let B:=1+I+k
  obtain ⟨hr,hR⟩:=schedule hd hA hcut
  change Q≤r^j*B at hQ
  have hri:1≤r:=by linarith
  have pR:p≤r:=hp.2.trans hR
  have np:0≤p:=by linarith [hp.1]
  have nb:0≤B:=by dsimp [B];linarith
  have bi:I≤B:=by dsimp [B];linarith
  have bk:k≤B:=by dsimp [B];linarith
  have bb:1≤B:=by dsimp [B];linarith
  have rp:r≤r^(j+1):=by
    simpa only [pow_one] using (pow_le_pow_right₀ hri (show 1≤j+1 by omega))
  have rj:r^j≤r^(j+1):=pow_le_pow_right₀ hri (by omega)
  have r₁:1≤r^(j+1):=one_le_pow₀ hri
  have budget:18*(1+r^j+3*p)≤r^(j+2):=by
    calc
      _≤90*r^(j+1):=by linarith only [pR,rp,rj,r₁]
      _≤r*r^(j+1):=mul_le_mul_of_nonneg_right hr (by positivity)
      _=r^(j+2):=(mul_comm r (r^(j+1))).trans ((pow_succ r (j+1)).symm)
  have whole:M≤r^(j+2)*B:=by
    refine hM.trans ?_
    calc
      _≤18*(B+r^j*B+(3*p)*B):=by
        have hh:3*p*k≤(3*p)*B:=mul_le_mul_of_nonneg_left bk (by positivity)
        linarith only [bi,hQ,hh]
      _=18*(1+r^j+3*p)*B:=by ring
      _≤_:=mul_le_mul_of_nonneg_right budget nb
  have eps:(2:ℝ)^(-4*(Precision.bits A K s:ℝ))≤1:=Real.rpow_le_one_of_one_le_of_nonpos
    (by norm_num) (by
      have h:(0:ℝ)≤Precision.bits A K s:=Nat.cast_nonneg _
      linarith only [h])
  have cap:r^(j+2)+1≤(2:ℝ)^(20*(Precision.bits A K s:ℝ)):=
    price_plus_one hd hA hcut hj hL
  calc
    _≤r^(j+2)*B+1:=add_le_add whole eps
    _≤(r^(j+2)+1)*B:=by rw [add_mul,one_mul];linarith only [bb]
    _≤_:=mul_le_mul_of_nonneg_right cap nb
end
end ColdStartV13.VisitTerminalOriginalCapDyadic
#print axioms ColdStartV13.VisitTerminalOriginalCapDyadic.actual
