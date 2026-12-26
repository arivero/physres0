"""One-dimensional cusp. Run python3.12 claim1_phase_fit.py. No random input."""
from math import pi, sqrt, sin
from fractions import Fraction
import numpy as np
from scipy.optimize import brentq
from scipy.special import gamma, jv


def rule(n, mode):
    """Yield signed kick durations, force-gradient flag and drift durations."""
    h = pi/n
    if mode == 'fourth':
        for _ in range(n):
            yield h/6, False, h/2
            yield 2*h/3, True, h/2
            yield h/6, False, 0
    else:
        w = h if mode=='verlet' else 4*sin(h/2)**2/h
        yield w/2, False, h
        for _ in range(n-1):
            yield w, False, h
        yield w/2, False, 0


def shoot(n, mode, v):
    # Propagate the full nonlinear ray and the Taylor jet at zero independently.
    x, p = 0., v
    a,b,c,d = 0.,1.,0.,0.
    h = pi/n
    for w, middle, drift in rule(n,mode):
        u = np.tanh(x)
        h2 = h*h/24 if middle else 0
        p -= w*u*(1-u*u)*(1-h2*(1-u*u)*(1-3*u*u))
        x += drift*p
        b -= w*(1-h2)*a
        d -= w*((1-h2)*c-4*(1-4*h2)*a**3/3)
        a += drift*b
        c += drift*d
    return x,a,c


def canonical(beta):
    # Integral of exp(i*(s^4/4 - tau*s^2/2)) up to phase.
    tau = -beta/sqrt(pi/2)
    if tau==0:
        value = gamma(.25)/sqrt(2)
    else:
        z = tau*tau/8
        value = pi/2*sqrt(abs(tau))*(np.exp(1j*pi/8)*jv(-.25,z)
                       + np.sign(tau)*np.exp(-1j*pi/8)*jv(.25,z))
    return abs(value)/(2*pi*(pi/2)**.25)


def fft_kernel(n,mode,eps,length=10,band=1.5):
    """Exact unitary split on a periodic grid with two smooth momentum windows."""
    size = 1 << (int(length*band/(pi*eps)).bit_length())
    x = np.arange(size)*length/size
    x[x>=length/2] -= length
    p = 2*pi*eps*np.fft.fftfreq(size,d=length/size)
    u = np.tanh(x)
    V = u*u/2  # common phase from V(0) removed
    Vmid = V - (pi/n)**2*(u*(1-u*u))**2/48
    t = np.clip((abs(p)-.38)/.32, 1.e-6, 1-1.e-6)
    window = 1/(1+np.exp(np.clip(1/(1-t)-1/t,-700,700)))
    psi = window+0j
    initial = np.linalg.norm(psi)
    cache = {}
    for w, flag, drift in rule(n, mode):
        if (w,flag) not in cache:
            cache[w,flag] = np.exp(-1j*w*(Vmid if flag else V)/eps)
        psi = np.fft.fft(np.fft.ifft(psi)*cache[w,flag])
        if drift:
            if drift not in cache:
                cache[drift] = np.exp(-.5j*drift*p*p/eps)
            psi *= cache[drift]
    assert abs(np.linalg.norm(psi)/initial-1)<1.e-11
    return abs(np.sum(psi*window))*eps**.75/length


def check():
    # Quartic-order phase difference in the half-trace.
    assert Fraction(1,720)-Fraction(1,864)==Fraction(1,4320)
    for n in [8,16,32,64]:
        _, v, _ = shoot(n,'verlet',0.)
        _, fitted, c = shoot(n,'fit',0.)
        _, high, _ = shoot(n,'fourth',0.)
        h = pi/n
        assert abs(fitted)<2.e-14
        assert abs(c-n*4*sin(h/2)**2*h**3/(2*sin(h)**4)) < 1.e-12
        root = brentq(lambda v: shoot(n,'verlet',v)[0],.1/n,2/n)
        print(n, 'scaled slopes, root, fitted cubic',n*n*v,n**4*high,n*root,c)
    assert abs(n*n*v+pi**3/24)<.001
    assert abs(n**4*high-pi**5/4320)<.0001
    assert abs(n*root-pi/sqrt(12))<.001
    # Hold n^order sqrt(eps) fixed in the two crossover regimes.
    for mode,order,scale,coefficient,ns in [
        ('verlet',2,1,-pi**3/24,[6,9,12,16]),
        ('fit',2,1,0,[6,9,12,16]),
        ('fourth',4,1,pi**5/4320,[2,3,4,5])]:
        target = canonical(coefficient/scale)
        for n in ns:
            eps = (scale/n**order)**2
            value = fft_kernel(n,mode,eps)
            print(mode, n, 'eps',eps,'scaled',value,'limit',target)
        if mode!='fourth':
            changed = fft_kernel(n,mode,eps,length=14,band=2)
            print('change length and band',abs(value-changed))
            assert abs(value-changed)<1.e-7


if __name__ == '__main__':
    check()
