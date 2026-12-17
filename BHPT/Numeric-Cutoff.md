# The explicit cutoff

The exact bound in guest-edge units is
\[
 N_*=\max(1,N_C,N_S,N_{P,C},A_1,\ldots,A_{16}).
\]
The complete host has order \(2n+1\); its threshold is \(2N_*+1\).
This specifies one integer by arithmetic, not an existentially chosen
cutoff. The notation does not ask for decimal expansion.

## Core and common density

Put \(R=10^{1000}\), \(Q=(\mathrm{classBound}(R)+1)R^2\), and
\(I=176000R^{100}Q\). Then
\[
 s=\max(2R^2,2\cdot10^{220},64\cdot10^{112}I),\qquad
 c=2I\max(s,10^{210},\mathrm{lowDensity}(R,I)).
\]
Here
\(\mathrm{classBound}(R)=(2R+1)(1+\sum_{i=0}^{2R^2}(2R^4+1)^i)\);
the exact Lean code writes the sum as a simple recurrence.
The core branch contributes
\[
 N_C=\max(s,\mathrm{orderBound}(R),I,2Q10^{120},\mathrm{lowOrder}(R,I)).
\]
The leaf-parent branch contributes
\[
 N_S=\left\lfloor
 \frac{\max(\mathrm{prepHostCutoff}(c),\mathrm{prepTerminalGeometryCutoff}(c))}{2}
 \right\rfloor.
\]
The floor by 2 is exact for this branch because the required host
order is odd. Do not divide the complete path bound by 2.

## Bare-path schedule

Let \(U=\mathrm{standardOrders}(c,\mathrm{pathSeed}(c),\mathrm{pathTiltSeed}(c))\)
and \(g=\min(U.\mathrm{hallTick},U.\mathrm{rawCTick}/2,\mathrm{pathRoadFloor}(U))\).
The final market cutoff is
\[
 N_{P,C}=U.\mathrm{p2LiteralCutoff}+U.\mathrm{hallSize}+33^4+
         (800U.f)^2+(400\mathrm{pathRoadDen}(U))^2+
         \lceil200/U.\mathrm{rawCTick}\rceil .
\]
Use \(z=\mathrm{pathPaidTolerance}(U,g)\), \(a=\mathrm{pathEarlySlack}(U,g)\)
and \(\mu=1/2\), then:
\[
\begin{aligned}
 \sigma&=\mathrm{pressureSigma}(c,a),&
 u&=\mathrm{unifiedPin}(c,a),&
 \tau&=\mathrm{unifiedTiny}(c,a,z),\\
 \chi&=\max(5,\lceil2617/\tau\rceil),&
 L&=\mathrm{unifiedL}(c,a,\mu,\tau),&
 w&=\mathrm{unifiedW}(c,a,\mu,\tau),\\
 \ell&=\lceil256(\mathrm{primaryMax}(c)+\mathrm{primaryMin}(c)/2)/a\rceil+1,\\
 K&=256w\ell\,2^{256w}+1,& k&=3K+16,&
 \zeta&=\mathrm{unifiedZodiac}(c,K,a,\mu,\tau),\\
 \delta&=\pi=\varepsilon_b=\zeta/8 .
\end{aligned}
\]
The functions are fixed rational expressions in PathConcretePressure,
PathConcreteUnifiedMesh, PathConcreteUnifiedPost and
PathConcreteUnifiedSetup. No parameters are chosen after \(n\) is known.
In the table, \(H=\mathrm{prepCoeff}(w,K)\),
\(J=\mathrm{pathGuardCoeff}(w,K)\), \(\rho=\mathrm{pathFloor}(c,a)\),
\(\alpha=\mathrm{pathAmp}(c)\), and \(C_f=\mathrm{pathFreshScale}(c,a)\).

| Ready gate | Exact contribution to the maximum |
|---|---|
| Start | `pathOpeningCutoff(U,w,K,k,primaryMax(c),ζ,u,π)` |
| Rank | `K+1` |
| Fill | `pathFillCutoff(w,K,c)` |
| Native | `pathNativeCutoff(w,K,c,k,L,a,u,τ,u,εb)` |
| Sampler | `pathSamplerCutoff(w,K,c,1,k,a,δ)` |
| Hooks | `hookCutoff(8k+1,9,4,δ)` |
| Area | `pathAreaCutoff(c)` |
| Screen | `pathScreenCutoff(w,K,χ,Cf,τ)` |
| Bad rows | `pathBadCutoff(w,K,σ)` |
| Pins | `pathPinTollCutoff(w,K,c,a,u)` |
| Clip | `pathClipCutoff(w,K,c,a)` |
| Bulk paid | `bulkPaidCutoff(K,5,5,J,20,α,ρ,εb,1/2,K+1,τ)` |
| Stage B tickets | `preparedScopedTicketCutoff(K,5,α,ρ,1/2,K+1,τ)` |
| Parity | `parityCut(z)` |
| Degree | `pathDegreeCutoff(w,K,c,a)` |
| Fence | `bulkGuardCutoff(8H²,20,L,τ)` |

## Exact Stage B ticket contribution

The table suppresses proof arguments, not arithmetic. For this gate
put \(B_r=2K+2\), \(C=K+1\), \(d=5\),
\(D=\mathrm{bulkPointConstant}(K,\alpha^K,\rho)\),
\(\rho'=\mathrm{bulkHostFraction}(K,D,\mu,C,\tau)\) and
\(\eta=\mathrm{bulkTolerance}(\rho')\).
The rounding record is \(P=\mathrm{matchingSchedule}(B_r,1,C,2,2,\eta)\),
with \(\lambda=P.\mathrm{lam}\), \(s'=P.\mathrm{surv}\) and \(j=P.J\).
Put \(\mathrm{role}=\rho^{-1}+(1+\rho^{-36}+\alpha^3\rho^{-36})/\mu\).
The gate is exactly
\[
 \mathrm{matchingCutoff}(B_r,1,K+d+6,C,2,2,\mathrm{bulkPairPrice}(K,D/\mu),\eta)
 +2^{16}+B_r+\mathrm{bulkReserveFloor}(\rho')+2j+
 \mathrm{stageBTailCut}\left(j,\mathrm{queryNumerator}
   \left(K,\lambda/(s')^{(B_r-1)j},\mathrm{role},D,\mu\right)\right).
\]
There is no extraction of a favorable existential witness.

## Magnitude and scope

For example, one term in the fence gate is
\(2^{\,2^{\,2^{\,2(4C+21)+2}}}\) with \(C=8H^2\).
This is a lower bound on the value of this sufficient threshold,
not an upper bound. A separate simple tower upper bound would have
to dominate all gates, including the reciprocal rational precisions
and the nested matching survival terms. This conservative threshold
does not purport to match the optimized paper cutoff or cover any
size below \(N_*\).

