# II.022 — Memoria Primorum
For finite N define S_N(T)=-(1/pi) sum_{p^m<=N} sin(m T log p)/(m p^(m/2)).
Its derivative is -(1/pi) sum_{n<=N} Lambda(n)/sqrt(n) cos(T log n).
The finite sum is analytic, so cannot have actual jumps. The unregularized Euler logarithm converges absolutely for Re(s)>1, not on the critical line by that argument.
Use triangular weights w_N(n)=1-log(n)/log(N), and exact archimedean density (Re digamma(1/4+iT/2)-log pi)/(2pi).
Independent numerical experiment on T=10..52, step .005, peak height >1.2: N=5000 gives 23 raw peaks and 10 windowed; N=50000 gives 71 raw peaks and 10 windowed. Windowed peaks at N=50000: 14.125,21.020,25.010,30.420,32.940,37.590,40.915,43.330,48.005,49.775. No zeros input to reconstruction. Minimum windowed density -0.06207 at N=50000, so positivity not established.
A fixed logarithmic interval has linear counting, not T log T. A spectral-parameter-dependent boundary phase defines a nonlinear spectral problem, not automatically a fixed self-adjoint operator. The quantization relation is TL-theta(T)=2pi k, so a count correction S requires phase -2pi S with this convention.
No proof of RH, no convergence certificate, no identification with a fixed operator, no physical frequency derivation. The exact explicit formula includes polar terms and complex zero arguments; this numerical density is not the full explicit formula. Lean audit pending.
