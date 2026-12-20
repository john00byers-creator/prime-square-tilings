// Long endpoints 2 and 1, finite exceptions. Compile with g++ -O3 -std=c++17 span.cpp -o span
// Run as ./span 53 to test primes from 5 to 53.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
using namespace std;
constexpr int cap=101;
using Four=array<int,4>;
using Count=uint64_t;
int p,mid,m,n,a,f,c,d,h,gap,Y[cap],X[cap];
int startFlag[4][cap]; // bit 0 forward, bit 1 reversed, indexed from each scan end
int lookup[cap+1];
int flip(int mask){return (mask>>1)|((mask&1)<<1);}
int sizeOf(int mask){return (mask&1)+(mask>>1);}
int value(int mask,int u,int v){return (mask&1)*u+(mask>>1)*v;}
Count roots,nodes,leaves;
struct Target{int x,y;Four residual;};
Target options[10];
int num;
Four required(int x,int y){
    return {p-a*x-(m-a)*y,p-a*y-(m-a)*x,
            p-f*x-(n-f)*y,p-f*y-(n-f)*x};
}
void saveResult(){
    ++leaves;
    if(leaves>3)return;
    cout<<"candidate m="<<m<<" n="<<n<<" a="<<a<<" f="<<f<<" X=";
    for(int i=0;i<p;i++)cout<<X[i]<<",";
    cout<<" Y=";
    for(int j=0;j<h;j++)cout<<Y[j]<<",";
    cout<<endl;
}
void advance(int i,int remY,int remX,int leftV,int leftH){
    ++nodes;
    // Contributions of earlier starts. The term with start 0 is handled below.
    Four base{};
    for(int j=max(1,i-h+1);j<i;++j)
        for(int k=0;k<4;++k)
            base[k]+=value(startFlag[k][j],Y[i-j],Y[h-1-i+j]);
    bool fresh=2*i<h, middleY=2*i==h-1;
    int high=fresh?remY:(i<h?Y[i]:0);
    int low=fresh?0:high;
    if(fresh && 2*i>=h-2)low=middleY?remY:0;
    for(int u=low;u<=high;u++){
      int top=fresh?(middleY?u:remY-u):(i<h?Y[h-1-i]:0);
      int bottom=fresh && 2*i<h-2?0:top;
      for(int v=bottom;v<=top;v++){
        int ry=remY;
        if(fresh){Y[i]=u;Y[h-1-i]=v;ry-=u+(middleY?0:v);}
        Four prior;
        for(int k=0;k<4;k++) prior[k]=base[k]+value(startFlag[k][0],u,v);
        for(int t=0;t<num;t++){
            auto &opt=options[t];
            if(i==mid && (opt.x!=1||opt.y!=1))continue;
            int rx=remX-opt.x-(i==mid?0:opt.y);
            if(rx<0||rx>(i<mid?3*(mid-i-1)+1:0))continue;
            bool ok=true;
            Four b;
            for(int k=0;k<4;k++){
                int need=opt.residual[k]-prior[k];
                if(need<0||lookup[need]<0){ok=false;break;}
                b[k]=lookup[need];
                if(2*i>gap && b[k]!=flip(startFlag[k^1][gap-i])){ok=false;break;}
            }
            if(!ok)continue;
            if(2*i==gap && (b[0]!=flip(b[1])||b[2]!=flip(b[3])))continue;
            int lv=leftV,lh=leftH;
            if(2*i<=gap){
                lv-=sizeOf(b[0]);lh-=sizeOf(b[2]);
                if(2*i<gap){lv-=sizeOf(b[1]);lh-=sizeOf(b[3]);}
            }
            int slots=2*max(0,gap-2*i-1);
            if(lv<0||lh<0||lv>slots||lh>slots)continue;
            X[i]=opt.x;X[p-1-i]=opt.y;
            for(int k=0;k<4;k++)startFlag[k][i]=b[k];
            if(i==mid){assert(!rx&&!ry&&!lv&&!lh);saveResult();}
            else advance(i+1,ry,rx,lv,lh);
        }
      }
    }
}
void search(){
    // Orient the tile to put the larger X and Y endpoints first.
    // Reverse each board scan independently to give a>m/2 and f>n/2.
    for(n=1;n<=mid;n++){
      if(5*n<2*p || 3*n-p>11)continue;
      m=p-n;
      a=n; f=max(2*p-4*n,5*n-2*p); {
        num=0;
        for(int x=0;x<=3;x++)for(int y=0;y<=3-x;y++){
            if(!x&&!y)continue;
            Four r=required(x,y);
            if(*min_element(r.begin(),r.end())>=0)options[num++]={x,y,r};
        }
        for(int L:{2}){
            Four edge=required(L,1);
            if(*min_element(edge.begin(),edge.end())<0)continue;
            for(c=2;c<p;c++)for(d=1;d<c && c+d<=p;d++){
                // Equal short endpoints were excluded in Section 3.
                fill_n(lookup,p+1,-1);
                for(int flag=0;flag<4;flag++)lookup[value(flag,c,d)]=flag;
                int useV=0,useH=0;bool ok=true;
                for(int k=0;k<4;k++){
                    int q=lookup[edge[k]];
                    if(q<0){ok=false;break;}
                    startFlag[k][0]=q;
                    (k<2?useV:useH)+=sizeOf(q);
                }
                if(!ok||useV>n||useH>m)continue;
                for(h=2;h<=mid+1;h++){
                    if(h==2 && c+d!=p)continue;
                    gap=p-h;
                    ++roots;
                    X[0]=L;X[p-1]=1; Y[0]=c;Y[h-1]=d;
                    advance(1,p-c-d,p-L-1,n-useV,m-useH);
                }
            }
        }
      }
    }
}
int main(int argc,char** argv){
    int limit=argc==2?atoi(argv[1]):31;
    if(limit<11||limit>cap)return 1;
    for(p=5;p<=limit;p+=2){
        bool prime=true;for(int q=3;q*q<=p;q+=2)if(p%q==0)prime=false;
        if(!prime)continue;
        mid=p/2;roots=nodes=leaves=0;
        search();
        cout<<"p="<<p<<" initial="<<roots<<" nodes="<<nodes<<" candidates="<<leaves<<endl;
    }
}
