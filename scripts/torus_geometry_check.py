# Exact/numerical check of the geometry of the blind proof of Theorem A (Section 2 of the proof; Sections 2 to 4 of the paper follow it).
# Coordinates: z = (sqrt((1+y)/2) e^{it}, sqrt((1-y)/2) e^{i(t+u)}); incidence <z,w> = z1 conj(w1) + z2 conj(w2) = 2^{-1/2}.
# Claims: input angles = (t,u) +- Gamma(x,y), Gamma=(A1,B1), cos B1 = -xy/sqrt((1-x^2)(1-y^2)), 0<B1<pi,
# (cos A1, sin A1) = (1+x+y, -sqrt D)/sqrt(2(1+x)(1+y)), D = 1-x^2-y^2;
# (B1)_x = y/((1-x^2) sqrt D), (A1)_x = (1+x-y)/(2(1+x) sqrt D); Gamma_xy = D^{-3/2} (kappa, 1), kappa = (x+y-1)/2.
# Density of the input height x on the incidence circle: 1/(2 pi sqrt D) per branch.
import numpy as np, sympy as sp
x, y = sp.symbols('x y', real=True)
D = 1 - x**2 - y**2
B1 = sp.acos(-x*y/sp.sqrt((1-x**2)*(1-y**2)))
A1 = sp.atan2(-sp.sqrt(D), 1+x+y)
rng = np.random.default_rng(7)
pts = [(rng.uniform(-.5,.5), rng.uniform(-.5,.5)) for _ in range(200)]
def maxerr(expr):
    f = sp.lambdify((x,y), expr, 'numpy')
    return max(abs(complex(f(a,b))) for a,b in pts)
print('B1_x  - claim:', maxerr(sp.diff(B1,x) - y/((1-x**2)*sp.sqrt(D))))
print('A1_x  - claim:', maxerr(sp.diff(A1,x) - (1+x-y)/(2*(1+x)*sp.sqrt(D))))
kap = (x+y-1)/2
print('A1_xy - claim:', maxerr(sp.diff(A1,x,y) - kap*D**sp.Rational(-3,2)))
print('B1_xy - claim:', maxerr(sp.diff(B1,x,y) - D**sp.Rational(-3,2)))
# symbolic simplification on the open square
print('symbolic A1_xy:', sp.simplify(sp.diff((1+x-y)/(2*(1+x)*sp.sqrt(D)), y) - kap*D**sp.Rational(-3,2)))
print('symbolic B1_xy:', sp.simplify(sp.diff(y/((1-x**2)*sp.sqrt(D)), y) - D**sp.Rational(-3,2)))
# Monte Carlo check of the branch formula and incidence
worst = 0.0
for _ in range(20000):
    yy = rng.uniform(-.5,.5); t = rng.uniform(0,2*np.pi); u = rng.uniform(0,2*np.pi); ph = rng.uniform(0,2*np.pi)
    z = np.array([np.sqrt((1+yy)/2)*np.exp(1j*t), np.sqrt((1-yy)/2)*np.exp(1j*(t+u))])
    zp = np.array([-np.conj(z[1]), np.conj(z[0])])
    w = (z + np.exp(1j*ph)*zp)/np.sqrt(2)
    assert abs(z[0]*np.conj(w[0]) + z[1]*np.conj(w[1]) - 2**-0.5) < 1e-12
    xx = 2*abs(w[0])**2 - 1
    if abs(xx) > 0.5: continue
    tw = np.angle(w[0]); uw = np.angle(w[1]) - tw
    Dv = 1-xx*xx-yy*yy
    b1 = np.arccos(-xx*yy/np.sqrt((1-xx*xx)*(1-yy*yy))); a1 = np.arctan2(-np.sqrt(Dv), 1+xx+yy)
    d1 = np.angle(np.exp(1j*(tw - t))); d2 = np.angle(np.exp(1j*(uw - u)))
    e = min(np.hypot(np.angle(np.exp(1j*(d1-a1))), np.angle(np.exp(1j*(d2-b1)))),
            np.hypot(np.angle(np.exp(1j*(d1+a1))), np.angle(np.exp(1j*(d2+b1)))))
    worst = max(worst, e)
print('branch formula, max error over samples:', worst)
# density of the input height: histogram vs 2 * 1/(2 pi sqrt D) on |x| < sqrt(1-y^2)
yy = 0.3; ph = rng.uniform(0, 2*np.pi, 2_000_000)
xs = np.sqrt(1-yy*yy)*np.cos(ph)
h, edges = np.histogram(xs, bins=40, range=(-0.5,0.5))
mid = (edges[1:]+edges[:-1])/2; dens = h/len(xs)/(edges[1]-edges[0])
pred = 1/(np.pi*np.sqrt(1-yy*yy-mid**2))
print('height density (two branches) max rel. error:', np.max(abs(dens/pred-1)))
