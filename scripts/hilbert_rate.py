# Hilbert case of claim (1): ||P_R S_0|| on L^2(SU(2)) = sup over j >= |mu| of |d^j_{mu,mu}(pi/2)| for |2mu| ~ R.
# d^j_{mm}(b) = cos(b/2)^{2m} P_{j-m}^{(0,2m)}(cos b) for m >= 0 (Edmonds). At b = pi/2: 2^{-m} P_{j-m}^{(0,2m)}(0).
# Exact check with mpmath on small cases, float (log-scaled) for the sweep.
import mpmath as mp
from scipy.special import eval_jacobi
import numpy as np
mp.mp.dps = 60
def d_exact(j2, m2, b):  # j2 = 2j, m2 = 2m (integers), Wigner small-d diagonal via sum formula
    j = mp.mpf(j2)/2; m = mp.mpf(m2)/2
    s = mp.mpf(0)
    for k in range(0, int(j2)+1):
        a1 = j + m - k; a2 = k; a3 = j - m - k
        if a1 < 0 or a3 < 0: continue
        num = (-1)**k * mp.sqrt(mp.factorial(j+m)**2 * mp.factorial(j-m)**2)
        den = mp.factorial(a1)*mp.factorial(a2)*mp.factorial(a3)*mp.factorial(k)
        s += num/den * mp.cos(b/2)**(2*j - 2*k) * mp.sin(b/2)**(2*k)
    return s
def d_jac(j2, m2):
    j = j2/2; m = abs(m2)/2
    n = int(round(j - m)); a = int(round(2*m))
    return 2.0**(-m) * eval_jacobi(n, 0, a, 0.0)
for (j2,m2) in [(4,2),(10,4),(21,7),(40,10)]:
    print('check', j2, m2, float(d_exact(j2,m2,mp.pi/2)), d_jac(j2,m2))
print('m=2mu   sup_j |d|   argmax 2j   m^{1/3}*sup')
for m2 in [10,20,40,80,160,320,640]:
    best=0; arg=None
    for j2 in range(m2, 8*m2+1, 2):
        v=abs(d_jac(j2,m2))
        if v>best: best=v; arg=j2
    print(m2, '%.5f'%best, arg, '%.4f'%(best*m2**(1/3)), 'ratio j/m %.3f'%(arg/m2))
