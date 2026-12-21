import ColdStartV13.VisitGaussianInitialSignedDonor
import ColdStartV13.VisitGaussianNativeTensorRows
open Set Filter Finset MeasureTheory
open ColdStartV13.Quadrature ColdStartV13.QuadratureTensor ColdStartV13.QuadratureTail
 
open ColdStartV13.VisitGaussianInitialFejerPrecision
namespace ColdStartV13.VisitGaussianNativePower
noncomputable section

theorem base {K L:ℕ} (hK:16≤K) (hKL:L≤K^3):
    (2:ℝ)^51*((L:ℝ)+1)^9≤(K:ℝ)^49:=by
  have hk:(16:ℝ)≤K:=by exact_mod_cast hK
  have h1:1≤(K:ℝ):=by linarith
  have h3:(L:ℝ)≤(K:ℝ)^3:=by exact_mod_cast hKL
  have hL:(L:ℝ)+1≤(K:ℝ)^4:=by
    have hm:=mul_le_mul_of_nonneg_right (show (2:ℝ)≤K by linarith) (pow_nonneg (show 0≤(K:ℝ) by positivity) 3)
    have hm':2*(K:ℝ)^3≤(K:ℝ)^4:=by
      simpa only [←pow_succ',show 3+1=4 by decide] using hm
    linarith only [hm',h3,one_le_pow₀ h1 (n:=3)]
  have hc:(2:ℝ)^51≤(K:ℝ)^13:=
    (show (2:ℝ)^51≤16^13 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hk _)
  calc _≤(K:ℝ)^13*((K:ℝ)^4)^9:=by gcongr
       _=(K:ℝ)^49:=by rw [←pow_mul,←pow_add]

/- Exact closed polynomial grade absorption. The big A is absolute and
doesn't depend on d, L, or the requested fit tolerance B. -/
theorem initial {K L A m d:ℕ} (hK:16≤K) (hL:14≤L) (hKL:L≤K^3)
    (hA:6602≤A) (hm:m=K^A) (hd:(d:ℝ)≤(2:ℝ)^L):
    (d:ℝ)*((2:ℝ)^51*((L:ℝ)+1)^9)^(66*L)≤((m-1:ℕ):ℝ)^(L-5)/3:=by
  let H:ℝ:=(2:ℝ)^51*((L:ℝ)+1)^9
  have hH:0≤H:=by positivity
  have hK2:(2:ℝ)≤(K:ℝ):=by exact_mod_cast (show 2≤K by omega)
  have hK1:(1:ℝ)≤(K:ℝ):=by linarith
  have hH49:H≤(K:ℝ)^49:=base hK hKL
  have hG:1≤(K:ℝ)^50:=one_le_pow₀ hK1
  have hdK:(d:ℝ)≤(K:ℝ)^L:=hd.trans (pow_le_pow_left₀ (by norm_num) hK2 _)
  have e:(K:ℝ)^1*(K:ℝ)^(49*66)=(K:ℝ)^(1+49*66):=by rw [pow_add]
  have hD:(d:ℝ)*H^(66*L)≤((K:ℝ)^50)^(66*((L-5)+6)):=by
    calc _≤(K:ℝ)^L*((K:ℝ)^49)^(66*L):=mul_le_mul hdK (pow_le_pow_left₀ hH hH49 _) (by positivity) (by positivity)
         _=((K:ℝ)^1*(K:ℝ)^(49*66))^L:=by simp only [pow_one,mul_pow,pow_mul]
         _=(K:ℝ)^((1+49*66)*L):=by rw [e,pow_mul]
         _≤(K:ℝ)^(50*(66*((L-5)+6))):=by
           apply pow_le_pow_right₀ hK1
           omega
         _=((K:ℝ)^50)^(66*((L-5)+6)):=(pow_mul _ _ _)
  exact hD.trans (absorb (by omega) (by omega) hm (by omega:2+2*66*50≤A) (zero_le_one.trans hG) le_rfl)
end
end ColdStartV13.VisitGaussianNativePower
#print axioms ColdStartV13.VisitGaussianNativePower.initial

open ColdStartV13.VisitGaussianClockInterpolate ColdStartV13.VisitGaussianNativePower
namespace ColdStartV13.VisitGaussianLocalNumeric
noncomputable section

def G (L:ℕ):ℝ:=2^51*((L:ℝ)+1)^9

theorem G_floor(L:ℕ): 3072≤G L ∧ 1≤G L ∧ (L:ℝ)≤G L ∧ 8*(L:ℝ)^2≤G L:=by
  have hL:0≤(L:ℝ):=by positivity
  have hS:1≤(L:ℝ)+1:=by linarith
  have h:=one_le_pow₀ hS (n:=9)
  have h₂:((L:ℝ)+1)^2≤((L:ℝ)+1)^9:=pow_le_pow_right₀ hS (by decide)
  have h₃:(L:ℝ)^2≤((L:ℝ)+1)^2:=pow_le_pow_left₀ hL (by linarith) 2
  have h₄:(L:ℝ)≤((L:ℝ)+1)^2:=by nlinarith only [sq_nonneg (L:ℝ),hL]
  unfold G
  refine ⟨?_,?_,?_,?_⟩ <;> norm_num <;> linarith only [h,h₂,h₃,h₄]

theorem horizontal {L n:ℕ} (hL:1≤L) (hn:n≤L):
    ((n.factorial:ℝ)*(8*(L:ℝ))^n)^2*(n:ℝ)≤(G L)^(3*L):=by
  have h:=G_floor L
  have hG:0≤G L:=zero_le_one.trans h.2.1
  have hFn:(n.factorial:ℝ)≤(n:ℝ)^n:=by exact_mod_cast Nat.factorial_le_pow n
  have hnL:(n:ℝ)≤L:=by exact_mod_cast hn
  have hh:(n.factorial:ℝ)*(8*(L:ℝ))^n≤(G L)^n:=by
    calc _≤(n:ℝ)^n*(8*(L:ℝ))^n:=mul_le_mul_of_nonneg_right hFn (by positivity)
         _=((n:ℝ)*(8*(L:ℝ)))^n:=(mul_pow _ _ _).symm
         _≤_:=pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_right hnL (by positivity)).trans
           ((by ring : (L:ℝ)*(8*(L:ℝ))=8*(L:ℝ)^2).le.trans h.2.2.2)) _
  calc _≤((G L)^n)^2*G L:=mul_le_mul (pow_le_pow_left₀ (by positivity) hh 2) (hnL.trans h.2.2.1) (by positivity) (by positivity)
       _=(G L)^(2*n+1):=by rw [←pow_mul,pow_add,pow_one,Nat.mul_comm n 2]
       _≤_:=pow_le_pow_right₀ h.2.1 (by omega)

theorem clock {L k:ℕ} (hk:k+5≤L) {Λ A:ℝ} (hΛ:0≤Λ) (hA:0≤A) (hΛB:Λ≤G L) (hAB:A≤G L):
    2*Kprice Λ 192 A (k+3)+Kprice Λ 192 A (k+4)≤(G L)^(10*L):=by
  have h:=G_floor L
  have hg:0≤G L:=zero_le_one.trans h.2.1
  have hh:16*Λ^4*192^2≤(G L)^7:=by
    have hconst:(16:ℝ)*192^2≤(G L)^3:=by
      exact (by norm_num:(16:ℝ)*192^2≤3072^3).trans (pow_le_pow_left₀ (by norm_num) h.1 _)
    calc _=((16:ℝ)*192^2)*Λ^4:=by ring
         _≤(G L)^3*(G L)^4:=by gcongr
         _=_:=by rw [←pow_add]
  have hpre:16*Λ^2*192^2*A≤(G L)^6:=by
    have hconst:(16:ℝ)*192^2≤(G L)^3:=by
      exact (by norm_num:(16:ℝ)*192^2≤3072^3).trans (pow_le_pow_left₀ (by norm_num) h.1 _)
    calc _=((16:ℝ)*192^2)*Λ^2*A:=by ring
         _≤(G L)^3*(G L)^2*G L:=by gcongr
         _=_:=by rw [←pow_add,←pow_succ]
  have Hb(n:ℕ)(hn:n≤L):Kprice Λ 192 A n≤(G L)^(7*L+6):=by
    unfold Kprice
    calc _≤((G L)^7)^n*(G L)^6:=mul_le_mul (pow_le_pow_left₀ (by positivity) hh _) hpre (by positivity) (by positivity)
         _=(G L)^(7*n+6):=by rw [←pow_mul,←pow_add]
         _≤_:=pow_le_pow_right₀ h.2.1 (by omega)
  calc _≤2*(G L)^(7*L+6)+(G L)^(7*L+6):=by gcongr <;> exact Hb _ (by omega)
       _=3*(G L)^(7*L+6):=by ring
       _≤G L*(G L)^(7*L+6):=mul_le_mul_of_nonneg_right (by linarith only [h.1]) (by positivity)
       _=(G L)^(7*L+7):=by rw [mul_comm,←pow_succ]
       _≤_:=pow_le_pow_right₀ h.2.1 (by omega)

theorem u_slope_cap {m k:ℕ} (hm:2≤m) (hk:6≤k):
    let b:=((m-1:ℕ):ℝ)
    (2+slopeNorm (m^2))*(2/b^(k+1))+16*(m:ℝ)^6*((1+valueNorm m)*(2/b^(k+1)))≤22000/b^(k-6):=by
  intro b
  have hb:1≤b:=by dsimp [b];exact_mod_cast (show 1≤m-1 by omega)
  have hb':0<b:=zero_lt_one.trans_le hb
  have hmb:(m:ℝ)≤2*b:=by
    dsimp [b];rw [Nat.cast_sub (by omega),Nat.cast_one]
    have h:(2:ℝ)≤m:=by exact_mod_cast hm
    linarith
  have h6:(m:ℝ)^6≤64*b^6:=by
    calc _≤(2*b)^6:=pow_le_pow_left₀ (by positivity) hmb _
         _=_:=by ring
  have h7:(m:ℝ)^7≤128*b^7:=by
    calc _≤(2*b)^7:=pow_le_pow_left₀ (by positivity) hmb _
         _=_:=by ring
  have hbase:b^6≤b^7:=pow_le_pow_right₀ hb (by decide)
  have hb7:1≤b^7:=one_le_pow₀ hb
  simp only [slopeNorm,valueNorm,Nat.cast_pow]
  calc _=(2+20*(m:ℝ)^6+32*(m:ℝ)^7)*(2/b^(k+1)):=by ring
       _≤(11000*b^7)/b^(k+1):=by
         rw [show (2+20*(m:ℝ)^6+32*(m:ℝ)^7)*(2/b^(k+1))=
           (2*(2+20*(m:ℝ)^6+32*(m:ℝ)^7))/b^(k+1) by ring]
         exact div_le_div_of_nonneg_right (by linarith only [h6,h7,hbase,hb7]) (by positivity)
       _=11000/b^(k-6):=by rw [show k+1=(k-6)+7 by omega,pow_add];field_simp
       _≤_:=div_le_div_of_nonneg_right (by norm_num) (by positivity)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 700000 in
theorem absorption {K L A m B d:ℕ} (hK:16≤K) (hL:34≤L) (hKL:L≤K^3)
    (hA:8040≤A) (hAB:2*(2*(B+8)+3)+1≤A) (hm:m=K^A) (hd:(d:ℝ)≤(2:ℝ)^L):
    let k:=L-5
    let b:=((m-1:ℕ):ℝ)
    (22000/b^(k-6))*Real.sqrt ((d:ℝ)*(G L)^(82*L))≤(((2:ℝ)^L)⁻¹)^(B+8):=by
  intro k b
  have hm':2≤m:=by rw [hm];exact (by omega:2≤K).trans (Nat.le_self_pow (by omega) _)
  have hGbase:G L≤(K:ℝ)^49:=base hK hKL
  have hG:=G_floor L
  have hJ:(G L)^(82*L)≤b^k:=by
    have hJ0:=VisitGaussianInitialFejerPrecision.absorb (K:=K) (A:=A) (m:=m) (D:=49) (c:=82) (k:=k)
      (by omega:3≤K) (by dsimp [k];omega:6≤k) hm (by omega) (zero_le_one.trans hG.2.1) hGbase
    have h:=pow_le_pow_right₀ hG.2.1 (show 82*L≤82*(k+6) by dsimp [k];omega)
    exact (h.trans hJ0).trans (div_le_self (by positivity) (by norm_num))
  have hscale:(2:ℝ)^(2*(2*(B+8)+3))≤b:=by
    have he:(2:ℕ)^(2*(2*(B+8)+3)+1)≤m:=by
      rw [hm]
      exact (Nat.pow_le_pow_right (by decide) hAB).trans (Nat.pow_le_pow_left (by omega) _)
    rw [pow_succ] at he
    have hn:(0:ℕ)<2^(2*(2*(B+8)+3)):=by positivity
    have hp:(2:ℕ)^(2*(2*(B+8)+3))≤m-1:=by omega
    change (2:ℝ)^(2*(2*(B+8)+3))≤((m-1:ℕ):ℝ)
    have hh:((2^(2*(2*(B+8)+3)):ℕ):ℝ)≤((m-1:ℕ):ℝ):=Nat.cast_le.mpr hp
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using hh
  have hb:0<b:=by dsimp [b];exact_mod_cast (show 0<m-1 by omega)
  have hp:22000≤(2:ℝ)^L:=(by norm_num:(22000:ℝ)≤2^15).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  let C:ℝ:=22000/b^(k-6)
  let J:ℝ:=(G L)^(82*L)
  have hC:0≤C:=div_nonneg (by norm_num) (pow_nonneg hb.le _)
  have hJ0:0≤J:=pow_nonneg (zero_le_one.trans hG.2.1) _
  have H:C^2*((d:ℝ)*J)≤(((2:ℝ)^L)⁻¹)^(2*(B+8)):=
    VisitGaussianLocalFitSchedule.tail (m:=m) (k:=k) (s:=k-6) (L:=L) (B:=2*(B+8)) (d:=d)
      hm' (by dsimp [k];omega) (by dsimp [k];omega) hd (by norm_num:0≤(22000:ℝ))
      hC hJ0 hp le_rfl hJ hscale
  refine le_of_sq_le_sq ?_ (by positivity)
  calc _=C^2*((d:ℝ)*J):=by
         change (C*Real.sqrt ((d:ℝ)*J))^2=_
         rw [mul_pow,Real.sq_sqrt (mul_nonneg (by positivity) hJ0)]
       _≤(((2:ℝ)^L)⁻¹)^(2*(B+8)):=H
       _=((((2:ℝ)^L)⁻¹)^(B+8))^2:=by rw [←pow_mul,Nat.mul_comm]

end
end ColdStartV13.VisitGaussianLocalNumeric
#print axioms ColdStartV13.VisitGaussianLocalNumeric.absorption

namespace ColdStartV13.VisitGaussianLocalNumeric
open ColdStartV13.QuadratureTensor ColdStartV13.QuadratureTail ColdStartV13.Quadrature
open Set
noncomputable section

theorem common {L d n:ℕ} (hL:1≤L) (hd:(d:ℝ)≤(2:ℝ)^L) (hn:n≤L):
    3*((d:ℝ)*(G L)^(66*L))≤(G L)^(82*L) ∧
    3*(((n.factorial:ℝ)*(8*(L:ℝ))^n)^2*((n:ℝ)*((d:ℝ)*(G L)^(66*L))))≤(G L)^(82*L):=by
  have h:=G_floor L
  have hg:0≤G L:=zero_le_one.trans h.2.1
  have hd':(d:ℝ)≤(G L)^L:=hd.trans (pow_le_pow_left₀ (by norm_num) (by linarith only [h.1]) _)
  have h₃:(3:ℝ)≤G L:=by linarith only [h.1]
  have hb:(d:ℝ)*(G L)^(66*L)≤(G L)^(67*L):=by
    calc _≤(G L)^L*(G L)^(66*L):=mul_le_mul_of_nonneg_right hd' (by positivity)
         _=_:=by rw [←pow_add];congr 1;omega
  constructor
  · calc _≤G L*(G L)^(67*L):=mul_le_mul h₃ hb (by positivity) hg
         _=(G L)^(67*L+1):=by rw [mul_comm,←pow_succ]
         _≤_:=pow_le_pow_right₀ h.2.1 (by omega)
  · calc _=3*(((n.factorial:ℝ)*(8*(L:ℝ))^n)^2*(n:ℝ))*((d:ℝ)*(G L)^(66*L)):=by ring
         _≤G L*(G L)^(3*L)*(G L)^(67*L):=by gcongr;exact horizontal hL hn
         _=(G L)^(70*L+1):=by rw [←pow_succ',←pow_add];congr 1;omega
         _≤_:=pow_le_pow_right₀ h.2.1 (by omega)

theorem clock_ceiling {L:ℕ} (hL:1≤L) {ρ a r:ℝ}
    (hρ:0≤ρ) (hρ1:ρ≤1) (ha:0≤a) (ha1:a≤1) (hr:0≤r) (hr1:r≤1):
    let N:=2*L-1
    let Λ:ℝ:=2^20*((L:ℝ)+1)^3
    let A:ℝ:=(ρ*a*r)^2*(2*(128*(2*(L:ℝ)+1)))^2
    1≤Λ ∧ (N:ℝ)≤Λ ∧
      2*(N:ℝ)*(2048*((N:ℝ)+1)^2)≤Λ ∧ 2*(N:ℝ)*(128*(2*(L:ℝ)+1))≤Λ ∧
        Λ≤G L ∧ 0≤A ∧ A≤G L:=by
  intro N Λ A
  let X:ℝ:=(L:ℝ)+1
  have hX:1≤X:=by dsimp [X];linarith only [Nat.cast_nonneg (α:=ℝ) L]
  have hX0:0≤X:=zero_le_one.trans hX
  have hN:(N:ℝ)≤2*X:=by have hN':N≤2*L:=Nat.sub_le _ _;exact (by exact_mod_cast hN':(N:ℝ)≤2*(L:ℝ)).trans (by dsimp [X];linarith)
  have hN':(N:ℝ)+1≤2*X:=by
    have h:N+1=2*L:=by dsimp [N];omega
    have hh:(N:ℝ)+1=2*(L:ℝ):=by exact_mod_cast h
    dsimp [X];linarith only [hh]
  have h2:(L:ℝ)*2+1≤2*X:=by dsimp [X];linarith
  have hX2:X^2≤X^3:=pow_le_pow_right₀ hX (by decide)
  have hX3:X≤X^3:=by simpa only [pow_one] using pow_le_pow_right₀ hX (show 1≤3 by decide)
  refine ⟨?_,?_,?_,?_,?_,by dsimp [A];positivity,?_⟩
  · change 1≤2^20*X^3
    linarith only [one_le_pow₀ hX (n:=3)]
  · exact hN.trans (by change 2*X≤2^20*X^3;linarith only [hX3,hX])
  · calc _≤2*(2*X)*(2048*(2*X)^2):=by gcongr
         _=32768*X^3:=by ring
         _≤Λ:=by change _≤2^20*X^3;gcongr;norm_num
  · calc _≤2*(2*X)*(128*(2*X)):=by gcongr;linarith only [h2]
         _=1024*X^2:=by ring
         _≤Λ:=by change _≤2^20*X^3;norm_num;linarith only [hX2,one_le_pow₀ hX (n:=3)]
  · change 2^20*X^3≤2^51*X^9
    gcongr <;> norm_num
  · have za:ρ*a≤1:=(mul_le_mul_of_nonneg_left ha1 hρ).trans (by simpa only [mul_one] using hρ1)
    have hz:ρ*a*r≤1:=(mul_le_mul_of_nonneg_right za hr).trans (by simpa only [one_mul] using hr1)
    have hg:2*(128*(2*(L:ℝ)+1))≤512*X:=by dsimp [X];linarith
    calc A≤1^2*(512*X)^2:=by dsimp [A];gcongr
         _=262144*X^2:=by ring
         _≤G L:=by change _≤2^51*X^9;gcongr <;> norm_num
end
end ColdStartV13.VisitGaussianLocalNumeric
#print axioms ColdStartV13.VisitGaussianLocalNumeric.clock_ceiling

